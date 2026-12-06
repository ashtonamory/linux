// SPDX-License-Identifier: GPL-2.0-only
/* Apple A7 (S5L8960X) HSIC baseband: the iPhone 5s's Qualcomm MDM9615
 * (cellular and GNSS) on EHCI0.
 *
 * The wiring comes from the apple,s5l8960x-hsic-baseband device tree node,
 * after the N51 ADT. iOS 12's AppleBasebandN41 powers it on with bb_on
 * (PMU GPIO 2) high, then a radio_on low pulse of the ADT's config[1]
 * (500 ms) with bb_rst released, and AppleUSBHSIC raises HOST_READY and
 * waits up to 500 ms for DEVICE_READY before the HSIC PHY (+0 |= 3,
 * +8 = cfg, +0 &= ~0x26, 20 us, +0 &= ~1, 1 ms) and the EHCI port reset.
 * The modem should then enumerate as 05c6:9033.
 *
 * This first stage only observes: it reads the baseband's pins, its PMU
 * GPIO registers and the power-domain states, and the HSIC PHY and EHCI
 * registers only when their domains are already on. It writes nothing. Its
 * readings are the baseline the power-on stage is gated on, as
 * apple-a7-wlan is on the iPad Air's.
 */
#include <linux/i2c.h>
#include <linux/io.h>
#include <linux/module.h>
#include <linux/of.h>
#include <linux/of_address.h>
#include <linux/regmap.h>

#define DRV_NAME "apple-a7-baseband"
#define PMGR_BASE 0x20e000000ULL
#define GPIO_BASE 0x20e300000ULL
#define PMU_GPIO_BASE 0x400
#define PMU_GPIO_LINES 16

struct a7_baseband {
	const char *name;
	u64 phy_base, ehci_base;
	u32 port, phy_config;
	u32 phy_domain_reg, host_domain_reg;
	struct device_node *pmu_np;
	u32 pmu_power_reg, pmu_ldo_reg;
	u32 host_ready, device_ready, radio_on, reset, reset_detect;
};

static struct a7_baseband bb;

/* What stage 1 saw. */
static int result = -EAGAIN;
static u32 phy_domain, host_domain;
static u32 pin_cfg[5];
static u32 pmu_power, pmu_ldo;
static int pmu_result = -EAGAIN;
static bool domains_on;
static u32 phy_control, phy_cfg;
static u32 ehci_caps[3], ehci_cmd, ehci_sts, ehci_cfgflag, portsc[4];
static unsigned int n_ports;

static const char *const pin_names[] = {
	"host-ready", "device-ready", "radio-on", "reset", "reset-detect",
};

static int status_get(char *buf, const struct kernel_param *unused)
{
	int len, i;

	len = scnprintf(buf, PAGE_SIZE,
			"board=%s\nresult=%d\nphy_domain=%08x\nhost_domain=%08x\n"
			"pmu_result=%d\npmu_power=%02x\npmu_ldo=%02x\n",
			bb.name ? bb.name : "none", result, phy_domain, host_domain,
			pmu_result, pmu_power, pmu_ldo);
	for (i = 0; i < ARRAY_SIZE(pin_names); i++)
		len += scnprintf(buf + len, PAGE_SIZE - len, "%s=%08x\n",
				 pin_names[i], pin_cfg[i]);
	len += scnprintf(buf + len, PAGE_SIZE - len, "domains_on=%u\n", domains_on);
	if (domains_on) {
		len += scnprintf(buf + len, PAGE_SIZE - len,
				 "phy_control=%08x\nphy_config=%08x\n"
				 "ehci_caps=%08x,%08x,%08x\nehci_cmd=%08x\nehci_sts=%08x\n"
				 "ehci_configflag=%08x\n",
				 phy_control, phy_cfg, ehci_caps[0], ehci_caps[1],
				 ehci_caps[2], ehci_cmd, ehci_sts, ehci_cfgflag);
		for (i = 0; i < n_ports && i < ARRAY_SIZE(portsc); i++)
			len += scnprintf(buf + len, PAGE_SIZE - len, "port%d=%08x\n",
					 i + 1, portsc[i]);
	}
	return len;
}
static const struct kernel_param_ops status_ops = { .get = status_get };
module_param_cb(status, &status_ops, NULL, 0400);

/* <&pinctrl N flags>: the pin number. */
static int bb_pin(struct device_node *node, const char *name, u32 *pin)
{
	struct of_phandle_args args;
	int ret = of_parse_phandle_with_args(node, name, "#gpio-cells", 0, &args);

	if (ret)
		return ret;
	ret = of_node_name_eq(args.np, "pinctrl") && args.args_count >= 1 ? 0 : -EINVAL;
	*pin = args.args[0];
	of_node_put(args.np);
	return ret;
}

/* <&pmu N>: the D2045 GPIO's configuration register. */
static int bb_pmu_line(struct device_node *node, const char *name, u32 *reg)
{
	struct of_phandle_args args;
	int ret = of_parse_phandle_with_fixed_args(node, name, 1, 0, &args);

	if (ret)
		return ret;
	if (bb.pmu_np && bb.pmu_np != args.np)
		ret = -EINVAL;
	else if (args.args[0] >= PMU_GPIO_LINES)
		ret = -EINVAL;
	if (ret) {
		of_node_put(args.np);
		return ret;
	}
	if (!bb.pmu_np)
		bb.pmu_np = args.np;
	else
		of_node_put(args.np);
	*reg = PMU_GPIO_BASE | args.args[0];
	return 0;
}

static int bb_domain_reg(struct device_node *domain, u32 *reg)
{
	u32 cells[2];

	if (!domain || !of_device_is_compatible(domain, "apple,pmgr-pwrstate") ||
	    of_property_read_u32_array(domain, "reg", cells, 2) || cells[1] != 4)
		return -ENODEV;
	*reg = cells[0];
	return 0;
}

static int bb_from_dt(void)
{
	struct device_node *node, *phy_np = NULL, *host_np = NULL;
	struct resource phy_res, ehci_res;
	int ret = -ENODEV;

	node = of_find_compatible_node(NULL, NULL, "apple,s5l8960x-hsic-baseband");
	if (!node || !of_device_is_available(node))
		goto out;
	if (of_property_read_string_index(of_root, "compatible", 0, &bb.name) ||
	    of_address_to_resource(node, 0, &phy_res) ||
	    of_address_to_resource(node, 1, &ehci_res) ||
	    resource_size(&phy_res) < 0x10 || resource_size(&ehci_res) < 0x10000 ||
	    of_property_read_u32(node, "apple,ehci-port", &bb.port) ||
	    of_property_read_u32(node, "apple,phy-config", &bb.phy_config) ||
	    bb_pmu_line(node, "apple,pmu-power", &bb.pmu_power_reg) ||
	    bb_pmu_line(node, "apple,pmu-ldo", &bb.pmu_ldo_reg) ||
	    bb_pin(node, "host-ready-gpios", &bb.host_ready) ||
	    bb_pin(node, "device-ready-gpios", &bb.device_ready) ||
	    bb_pin(node, "radio-on-gpios", &bb.radio_on) ||
	    bb_pin(node, "reset-gpios", &bb.reset) ||
	    bb_pin(node, "reset-detect-gpios", &bb.reset_detect))
		goto out;
	/* The HSIC PHY power state; its parent is the EHCI's USB2HOST one. */
	phy_np = of_parse_phandle(node, "power-domains", 0);
	host_np = phy_np ? of_parse_phandle(phy_np, "power-domains", 0) : NULL;
	if (bb_domain_reg(phy_np, &bb.phy_domain_reg) ||
	    bb_domain_reg(host_np, &bb.host_domain_reg))
		goto out;
	bb.phy_base = phy_res.start;
	bb.ehci_base = ehci_res.start;
	ret = 0;
out:
	of_node_put(host_np);
	of_node_put(phy_np);
	of_node_put(node);
	return ret;
}

static int exact_pmic(struct device *dev, const void *expected)
{
	struct i2c_client *client = i2c_verify_client(dev);

	return client && dev->of_node == expected;
}

/* Reads only, past the regmap cache: the PMU's own values. */
static int read_pmu(void)
{
	struct device *pmic = bus_find_device(&i2c_bus_type, NULL, bb.pmu_np, exact_pmic);
	struct regmap *map;
	int ret;

	if (!pmic)
		return -ENODEV;
	map = dev_get_regmap(pmic, NULL);
	if (!pmic->driver || !map || regmap_get_val_bytes(map) != 1)
		ret = -ENODEV;
	else
		ret = regmap_read_bypassed(map, bb.pmu_power_reg, &pmu_power) ?:
		      regmap_read_bypassed(map, bb.pmu_ldo_reg, &pmu_ldo);
	put_device(pmic);
	return ret;
}

/* The PMGR's request and actual state nibbles: both 0xf when on. */
static bool domain_on(u32 state)
{
	return (state & 15) == 15 && ((state >> 4) & 15) == 15;
}

static int __init baseband_init(void)
{
	void __iomem *pmgr = NULL, *gpio = NULL, *phy = NULL, *ehci = NULL;
	u32 pins[5];
	int i;

	result = bb_from_dt();
	if (result)
		return -ENODEV;
	pins[0] = bb.host_ready;
	pins[1] = bb.device_ready;
	pins[2] = bb.radio_on;
	pins[3] = bb.reset;
	pins[4] = bb.reset_detect;

	pmgr = ioremap(PMGR_BASE, max(bb.phy_domain_reg, bb.host_domain_reg) + 4);
	gpio = ioremap(GPIO_BASE, 0x1000);
	if (!pmgr || !gpio) {
		result = -ENOMEM;
		goto out;
	}
	phy_domain = readl(pmgr + bb.phy_domain_reg);
	host_domain = readl(pmgr + bb.host_domain_reg);
	for (i = 0; i < ARRAY_SIZE(pins); i++)
		pin_cfg[i] = readl(gpio + pins[i] * 4);
	pmu_result = read_pmu();

	/* The PHY and EHCI registers answer only with their domains on: a read
	 * of a gated block can stall the bus, so stage 1 never powers one up
	 * to look and reads them only when something else already has.
	 */
	domains_on = domain_on(phy_domain) && domain_on(host_domain);
	if (domains_on) {
		phy = ioremap(bb.phy_base, 0x10);
		ehci = ioremap(bb.ehci_base, 0x100);
		if (!phy || !ehci) {
			result = -ENOMEM;
			goto out;
		}
		phy_control = readl(phy);
		phy_cfg = readl(phy + 8);
		for (i = 0; i < 3; i++)
			ehci_caps[i] = readl(ehci + i * 4);
		ehci_cmd = readl(ehci + 0x10);
		ehci_sts = readl(ehci + 0x14);
		ehci_cfgflag = readl(ehci + 0x50);
		n_ports = ehci_caps[1] & 0xf;
		for (i = 0; i < n_ports && i < ARRAY_SIZE(portsc); i++)
			portsc[i] = readl(ehci + 0x54 + i * 4);
	}
	result = 0;
	pr_info(DRV_NAME ": %s: EHCI %#llx port %u, HSIC PHY %#llx; domains phy=%08x host=%08x; PMU power=%02x ldo=%02x (%d)\n",
		bb.name, bb.ehci_base, bb.port, bb.phy_base, phy_domain, host_domain,
		pmu_power, pmu_ldo, pmu_result);
	pr_info(DRV_NAME ": pins host_ready=%08x device_ready=%08x radio_on=%08x reset=%08x reset_detect=%08x\n",
		pin_cfg[0], pin_cfg[1], pin_cfg[2], pin_cfg[3], pin_cfg[4]);
out:
	if (ehci)
		iounmap(ehci);
	if (phy)
		iounmap(phy);
	if (gpio)
		iounmap(gpio);
	if (pmgr)
		iounmap(pmgr);
	/* Stays loaded, so its status can be read. */
	return 0;
}

static void __exit baseband_exit(void)
{
	of_node_put(bb.pmu_np);
}

module_init(baseband_init);
module_exit(baseband_exit);
MODULE_DESCRIPTION("Apple A7 HSIC baseband (MDM9615) owner");
MODULE_LICENSE("GPL");
