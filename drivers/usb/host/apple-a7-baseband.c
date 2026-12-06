// SPDX-License-Identifier: GPL-2.0-only
/* Apple A7 (S5L8960X) HSIC baseband: the iPhone 5s's Qualcomm MDM9615
 * (cellular and GNSS) on EHCI0.
 *
 * The wiring comes from the apple,s5l8960x-hsic-baseband device tree node,
 * after the N51 ADT. iOS 12's AppleBasebandN41 powers it on with bb_on
 * (PMU GPIO 2) high, then a radio_on low pulse of the ADT's config[1]
 * (500 ms) with bb_rst released, and AppleUSBHSIC raises HOST_READY and
 * waits up to 500 ms for DEVICE_READY around the HSIC PHY (+0 |= 3,
 * +8 = cfg, +0 &= ~0x26, 20 us, +0 &= ~1, 1 ms) and the EHCI port reset.
 * The modem should then enumerate as 05c6:9033.
 *
 * Loaded alone, the module only observes: it reads the baseband's pins, its
 * PMU GPIO registers and the power-domain states, and the HSIC PHY and EHCI
 * registers only when their domains are already on. With power_on=1 it then
 * powers the baseband up, but only from the exact state measured on an N51
 * (2026-12-06), as apple-a7-wlan does from the iPad Air's: a board that
 * differs is logged and nothing is written. A baseband that does not
 * enumerate is powered down again, every step undone in reverse.
 */
#include <linux/delay.h>
#include <linux/device.h>
#include <linux/dma-direct.h>
#include <linux/dma-mapping.h>
#include <linux/gpio/consumer.h>
#include <linux/gpio/driver.h>
#include <linux/gpio/machine.h>
#include <linux/i2c.h>
#include <linux/io.h>
#include <linux/irqdomain.h>
#include <linux/module.h>
#include <linux/mutex.h>
#include <linux/of.h>
#include <linux/of_address.h>
#include <linux/of_device.h>
#include <linux/platform_device.h>
#include <linux/pm_domain.h>
#include <linux/pm_runtime.h>
#include <linux/regmap.h>
#include <linux/usb.h>
#include <linux/usb/hcd.h>
#include "ehci.h"

#define DRV_NAME "apple-a7-baseband"
#define PMGR_BASE 0x20e000000ULL
#define GPIO_BASE 0x20e300000ULL
#define PMU_GPIO_BASE 0x400
#define PMU_GPIO_LINES 16

/* Measured on an N51 at boot (2026-12-06), the baseband off: the state the
 * power-on below was written from.
 */
#define N51_PMU_POWER 0x09		/* bb_on: output, low */
#define N51_PMU_LDO 0x01		/* bb_ldo: not driven */
#define N51_HOST_READY 0x00072a02	/* output, low */
#define N51_RADIO_ON 0x00072a01		/* input, pulled high: released */
/* The GPIO mode field. Linux releases a line as input with its interrupt off
 * (7), not mode 0 as iBoot leaves radio_on: both are an input.
 */
#define GPIO_MODE GENMASK(3, 1)
#define GPIO_MODE_INPUT_IRQ_OFF (7 << 1)
/* The D2045 GPIO word apple-a7-wlan writes to release the 5s Wi-Fi reset:
 * output, high.
 */
#define PMU_OUTPUT_HIGH 0x0b
#define EHCI_CAPLENGTH 0x01000010

struct a7_baseband {
	const char *name;
	u64 phy_base, ehci_base;
	u32 ehci_irq;
	u32 port, phy_config;
	u16 usb_pid;			/* unused: no boot ROM query */
	struct device_node *phy_np;	/* the HSIC PHY power state */
	u32 phy_domain_reg, host_domain_reg;
	struct device_node *pmu_np;
	u32 pmu_power_reg, pmu_ldo_reg;
	u32 host_ready, device_ready, radio_on, reset, reset_detect;
};

static struct a7_baseband bb;
static const struct a7_baseband *board = &bb;

/* The USB core needs a real bound driver for the HCD's device. */
static int consumer_probe(struct platform_device *pdev) { return 0; }
static struct platform_driver consumer_driver = {
	.probe = consumer_probe,
	.driver = { .name = DRV_NAME, .owner = THIS_MODULE },
};

#include "apple-a7-wlan-hcd.h"

static bool power_on;
module_param(power_on, bool, 0400);

/* What the observation saw. */
static int result = -EAGAIN;
static u32 phy_domain, host_domain;
static u32 pin_cfg[5];
static u32 pmu_power, pmu_ldo;
static int pmu_result = -EAGAIN;
static bool domains_on;
static u32 phy_control, phy_cfg;
static u32 ehci_caps[3], ehci_cmd, ehci_sts, ehci_cfgflag, portsc[4];

/* What the power-on did. */
static int power_result = -EAGAIN;
static const char *power_step = "not requested";
static u32 pmu_power_on, pmu_ldo_on, pmu_power_after, pmu_ldo_after;
static bool alive;
static u32 alive_ms, reset_after, reset_detect_after;
static bool device_ready_seen;
static u32 device_ready_before, device_ready_ms;
static u32 domains_active[2], phy_running, phy_cfg_running;
static u32 ehci_initial[7];
static bool retained, stuck;

static struct platform_device *pdev;
static struct of_phandle_args domain_spec = { .args_count = 0 };
static struct device *pmic;
static struct regmap *pmu_map;
static struct gpio_device *gdev;
static struct gpio_desc *host_ready_d, *radio_on_d;
static void __iomem *pmgr, *gpio, *phy, *ehci;
static bool attached, pm_enabled, resumed, consumer_registered, lookup_installed;
static bool power_touched, ldo_touched, radio_touched, host_touched, phy_touched;
static bool ehci_valid;
static u32 phy_control_before, phy_cfg_before;

/* What the last relink did. */
static DEFINE_MUTEX(relink_lock);
static int relink_count, relink_result = -EAGAIN;
static const char *relink_step = "none";
static u32 relink_ready_before, relink_ready_ms, relink_phy;
static int relink_dr_low_ms = -2;
/* AppleUSBHSIC writes 1 << (port - 1) here for its HSIC ports whenever it
 * powers the controller (the ADT's hsic-enabled).
 */
#define EHCI_HSIC_PORTS 0xb0
static u32 hsic_ports_before, hsic_ports_after;
static bool hsic_ports_touched;

static const char *const pin_names[] = {
	"host-ready", "device-ready", "radio-on", "reset", "reset-detect",
};

static int ports_get(char *buf, int len, const char *name, const u32 *ports)
{
	unsigned int i, n = max(n_ports, 3U);

	len += scnprintf(buf + len, PAGE_SIZE - len, "%s=", name);
	for (i = 0; i < n && i < HCS_N_PORTS_MAX; i++)
		len += scnprintf(buf + len, PAGE_SIZE - len, "%s%08x",
				 i ? "," : "", ports[i]);
	return len + scnprintf(buf + len, PAGE_SIZE - len, "\n");
}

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
	len += scnprintf(buf + len, PAGE_SIZE - len,
			 "power_on=%u\npower_result=%d\npower_step=%s\n"
			 "pmu_power_on=%02x\npmu_ldo_on=%02x\n"
			 "alive=%u\nalive_ms=%u\nreset_after=%08x\nreset_detect_after=%08x\n"
			 "domains_active=%08x,%08x\nphy_before=%08x,%08x\nphy_running=%08x,%08x\n"
			 "device_ready_before=%08x\ndevice_ready_seen=%u\ndevice_ready_ms=%u\n"
			 "enumerate_result=%d\nusb_id=%04x:%04x\nusb_speed=%u\n"
			 "retained=%u\nstuck=%u\npmu_power_after=%02x\npmu_ldo_after=%02x\n",
			 power_on, power_result, power_step, pmu_power_on, pmu_ldo_on,
			 alive, alive_ms, reset_after, reset_detect_after,
			 domains_active[0], domains_active[1], phy_control_before,
			 phy_cfg_before, phy_running, phy_cfg_running,
			 device_ready_before, device_ready_seen, device_ready_ms,
			 enumerate_result, radio_vid, radio_pid, radio_speed,
			 retained, stuck, pmu_power_after, pmu_ldo_after);
	len += scnprintf(buf + len, PAGE_SIZE - len,
			 "relink_count=%d\nrelink_result=%d\nrelink_step=%s\n"
			 "relink_ready_before=%u\nrelink_ready_ms=%u\nrelink_phy=%08x\n"
			 "relink_dr_low_ms=%d\nhsic_ports=%08x,%08x\n",
			 relink_count, relink_result, relink_step, relink_ready_before,
			 relink_ready_ms, relink_phy, relink_dr_low_ms, hsic_ports_before,
			 hsic_ports_after);
	return ports_get(buf, len, "live_ports", live_ports);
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
	struct device_node *node, *host_np = NULL;
	struct resource phy_res, ehci_res;
	u32 cell[2];
	int ret = -ENODEV;

	node = of_find_compatible_node(NULL, NULL, "apple,s5l8960x-hsic-baseband");
	if (!node || !of_device_is_available(node))
		goto out;
	if (of_property_read_string_index(of_root, "compatible", 0, &bb.name) ||
	    of_address_to_resource(node, 0, &phy_res) ||
	    of_address_to_resource(node, 1, &ehci_res) ||
	    resource_size(&phy_res) < 0x10 || resource_size(&ehci_res) < 0x10000 ||
	    of_property_read_u32_array(node, "interrupts", cell, 2) || cell[0] != 0 ||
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
	bb.phy_np = of_parse_phandle(node, "power-domains", 0);
	host_np = bb.phy_np ? of_parse_phandle(bb.phy_np, "power-domains", 0) : NULL;
	if (bb_domain_reg(bb.phy_np, &bb.phy_domain_reg) ||
	    bb_domain_reg(host_np, &bb.host_domain_reg))
		goto out;
	bb.ehci_irq = cell[1];
	bb.phy_base = phy_res.start;
	bb.ehci_base = ehci_res.start;
	ret = 0;
out:
	of_node_put(host_np);
	of_node_put(node);
	return ret;
}

static int exact_pmic(struct device *dev, const void *expected)
{
	struct i2c_client *client = i2c_verify_client(dev);

	return client && dev->of_node == expected;
}

static int acquire_pmu(void)
{
	pmic = bus_find_device(&i2c_bus_type, NULL, bb.pmu_np, exact_pmic);
	if (!pmic)
		return -ENODEV;
	pmu_map = dev_get_regmap(pmic, NULL);
	if (!pmic->driver || !pmu_map || regmap_get_val_bytes(pmu_map) != 1)
		return -ENODEV;
	return 0;
}

/* Reads only, past the regmap cache: the PMU's own values. */
static int read_pmu(u32 *power, u32 *ldo)
{
	return regmap_read_bypassed(pmu_map, bb.pmu_power_reg, power) ?:
	       regmap_read_bypassed(pmu_map, bb.pmu_ldo_reg, ldo);
}

/* Write a PMU GPIO word and read it back from the PMU itself. */
static int write_pmu(u32 reg, u32 value, u32 *seen)
{
	int ret = regmap_write(pmu_map, reg, value);

	if (!ret)
		ret = regmap_read_bypassed(pmu_map, reg, seen);
	return ret ?: (*seen == value ? 0 : -EIO);
}

/* The PMGR's request and actual state nibbles: both 0xf when on. */
static bool domain_on(u32 state)
{
	return (state & 15) == 15 && ((state >> 4) & 15) == 15;
}

/* As apple-a7-wlan: fully on, or clock-gated under auto-PM. */
static bool domain_ready(u32 state)
{
	u32 actual = (state >> 4) & 15;

	return (state & 15) == 15 &&
	       (actual == 15 || ((state & (1U << 28)) && actual == 4));
}

static void ehci_state(void __iomem *base, u32 *values)
{
	static const u32 offsets[] = {0, 4, 8, 0x14, 0x18, 0x40, 0x4c};
	int i;

	for (i = 0; i < 7; i++)
		values[i] = readl(base + 0x10 + offsets[i]);
}

static struct gpiod_lookup_table bb_lookup = {
	.dev_id = DRV_NAME,
	.table = {
		{ .chip_hwnum = 0, .con_id = "host-ready", .flags = GPIO_ACTIVE_HIGH },
		{ .chip_hwnum = 0, .con_id = "radio-on", .flags = GPIO_ACTIVE_HIGH },
		{ }
	}
};

static int acquire_pins(struct device *dev)
{
	struct device_node *node = of_find_node_by_path("/soc/pinctrl@20e300000");
	const char *label;

	if (!node)
		return -ENODEV;
	gdev = gpio_device_find_by_fwnode(of_fwnode_handle(node));
	of_node_put(node);
	if (IS_ERR_OR_NULL(gdev)) {
		gdev = NULL;
		return -ENODEV;
	}
	label = gpio_device_get_label(gdev);
	if (!label)
		return -ENODEV;
	bb_lookup.table[0].key = label;
	bb_lookup.table[0].chip_hwnum = bb.host_ready;
	bb_lookup.table[1].key = label;
	bb_lookup.table[1].chip_hwnum = bb.radio_on;
	gpiod_add_lookup_table(&bb_lookup);
	lookup_installed = true;
	/* As they are: HOST_READY is already an output, radio_on an input. */
	host_ready_d = gpiod_get(dev, "host-ready", GPIOD_ASIS);
	if (IS_ERR(host_ready_d)) {
		int ret = PTR_ERR(host_ready_d);

		host_ready_d = NULL;
		return ret;
	}
	radio_on_d = gpiod_get(dev, "radio-on", GPIOD_ASIS);
	if (IS_ERR(radio_on_d)) {
		int ret = PTR_ERR(radio_on_d);

		radio_on_d = NULL;
		return ret;
	}
	return 0;
}

static u32 pin(u32 n)
{
	return readl(gpio + n * 4);
}

/* AppleUSBHSIC's PHY bring-up, with the node's cfg. */
static void phy_start(void)
{
	writel(readl(phy) | 3, phy);
	writel(bb.phy_config, phy + 8);
	writel(readl(phy) & ~0x26U, phy);
	udelay(20);
	writel(readl(phy) & ~1U, phy);
	udelay(1000);
}

/* radio_on as iBoot leaves it or as a power-down released it: an input,
 * reading high, every other field as measured.
 */
static bool radio_on_released(u32 cfg)
{
	u32 mode = cfg & GPIO_MODE;

	return (cfg & ~GPIO_MODE) == (N51_RADIO_ON & ~GPIO_MODE) &&
	       (mode == (N51_RADIO_ON & GPIO_MODE) || mode == GPIO_MODE_INPUT_IRQ_OFF);
}

/* Undo the power-on in reverse. Anything that cannot be undone safely
 * (a controller that will not halt) is kept until reboot.
 */
static void power_down(void)
{
	if (ehci_valid && !hcd_finish(ehci, ehci_initial)) {
		pr_err(DRV_NAME ": the EHCI controller did not halt; keeping it, the PHY and the baseband powered until reboot\n");
		stuck = true;
		return;
	}
	if (host_touched)
		gpiod_set_raw_value_cansleep(host_ready_d, 0);
	if (hsic_ports_touched)
		writel(hsic_ports_before, ehci + EHCI_HSIC_PORTS);
	if (phy_touched) {
		writel(phy_cfg_before, phy + 8);
		writel(phy_control_before, phy);
	}
	if (resumed && pm_runtime_put_sync_suspend(&pdev->dev) < 0) {
		pr_err(DRV_NAME ": the HSIC power domains did not go off; keeping them until reboot\n");
		stuck = true;
		return;
	}
	if (pm_enabled)
		pm_runtime_disable(&pdev->dev);
	if (attached && pm_genpd_remove_device(&pdev->dev)) {
		stuck = true;
		return;
	}
	if (pdev)
		platform_device_unregister(pdev);
	pdev = NULL;
	if (consumer_registered)
		platform_driver_unregister(&consumer_driver);
	consumer_registered = false;
	if (radio_touched)
		gpiod_direction_input(radio_on_d);
	/* As AppleBasebandN41's power cycle: the regulator first, then bb_on. */
	if (ldo_touched) {
		regmap_write(pmu_map, bb.pmu_ldo_reg, pmu_ldo);
		msleep(100);
	}
	if (power_touched)
		regmap_write(pmu_map, bb.pmu_power_reg, pmu_power);
	if (pmu_map)
		read_pmu(&pmu_power_after, &pmu_ldo_after);
	if (radio_on_d)
		gpiod_put(radio_on_d);
	if (host_ready_d)
		gpiod_put(host_ready_d);
	radio_on_d = host_ready_d = NULL;
	if (lookup_installed)
		gpiod_remove_lookup_table(&bb_lookup);
	lookup_installed = false;
	if (gdev)
		gpio_device_put(gdev);
	gdev = NULL;
	if (pmic)
		put_device(pmic);
	pmic = NULL;
	pmu_map = NULL;
	retained = false;
}

/* The baseband's own power-on: bb_on, the regulator, the radio_on pulse,
 * and up to 3 s for reset_det.
 */
static int radio_power(void)
{
	int ret, i;

	/* bb_on, then the regulator iOS's userland turns on for USB. */
	power_step = "bb_on";
	power_touched = true;
	ret = write_pmu(bb.pmu_power_reg, PMU_OUTPUT_HIGH, &pmu_power_on);
	if (ret)
		return ret;
	power_step = "bb_ldo";
	ldo_touched = true;
	ret = write_pmu(bb.pmu_ldo_reg, PMU_OUTPUT_HIGH, &pmu_ldo_on);
	if (ret)
		return ret;
	msleep(100);

	/* radio_on: low for config[1] (500 ms), then released. */
	power_step = "radio_on";
	radio_touched = true;
	ret = gpiod_direction_output_raw(radio_on_d, 0);
	if (ret)
		return ret;
	msleep(500);
	ret = gpiod_direction_input(radio_on_d);
	if (ret)
		return ret;
	/* reset_det high is "radio alive" to AppleBasebandN41. */
	for (i = 0; i < 300; i++) {
		if (pin(bb.reset_detect) & 1) {
			alive = true;
			break;
		}
		msleep(10);
	}
	alive_ms = i * 10;
	reset_after = pin(bb.reset);
	reset_detect_after = pin(bb.reset_detect);
	device_ready_before = pin(bb.device_ready);
	pr_info(DRV_NAME ": %s: baseband %s after %u ms (reset %08x, reset_det %08x, DEVICE_READY %08x)\n",
		bb.name, alive ? "alive" : "not alive", alive_ms, reset_after,
		reset_detect_after, device_ready_before);
	return 0;
}

static int radio_result = -EAGAIN;
static void radio_work_fn(struct work_struct *work)
{
	radio_result = radio_power();
}
static DECLARE_DELAYED_WORK(radio_work, radio_work_fn);

static void hsic_enable(void)
{
	if (!hsic_ports_touched) {
		hsic_ports_before = readl(ehci + EHCI_HSIC_PORTS);
		hsic_ports_touched = true;
	}
	writel(hsic_ports_before | BIT(bb.port - 1), ehci + EHCI_HSIC_PORTS);
	hsic_ports_after = readl(ehci + EHCI_HSIC_PORTS);
}

/* As iOS: the HSIC link up and HOST_READY high before the baseband is
 * powered, so its boot ROM finds a host at once.
 */
static bool link_first = true;
module_param(link_first, bool, 0400);

static int power_up(void)
{
	int ret, i;

	power_step = "gate";
	if (domains_on || pmu_result || pmu_power != N51_PMU_POWER ||
	    pmu_ldo != N51_PMU_LDO || pin_cfg[0] != N51_HOST_READY ||
	    !radio_on_released(pin_cfg[2])) {
		pr_warn(DRV_NAME ": %s differs from the N51 baseline (domains %u, PMU %02x/%02x, HOST_READY %08x, radio_on %08x); writing nothing\n",
			bb.name, domains_on, pmu_power, pmu_ldo, pin_cfg[0], pin_cfg[2]);
		return -EPROTO;
	}
	phy = ioremap(bb.phy_base, 0x10);
	ehci = ioremap(bb.ehci_base, 0x10000);
	if (!phy || !ehci)
		return -ENOMEM;

	power_step = "device";
	pdev = platform_device_register_simple(DRV_NAME, -1, NULL, 0);
	if (IS_ERR(pdev)) {
		ret = PTR_ERR(pdev);
		pdev = NULL;
		return ret;
	}
	ret = acquire_pmu() ?: acquire_pins(&pdev->dev);
	if (ret)
		return ret;

	if (!link_first) {
		ret = radio_power();
		if (ret)
			return ret;
	}

	/* The HSIC PHY and EHCI0 power states, through genpd. */
	power_step = "domains";
	domain_spec.np = bb.phy_np;
	ret = of_genpd_add_device(&domain_spec, &pdev->dev);
	if (ret)
		return ret;
	attached = true;
	pm_runtime_enable(&pdev->dev);
	pm_enabled = true;
	ret = pm_runtime_resume_and_get(&pdev->dev);
	if (ret < 0)
		return ret;
	resumed = true;
	domains_active[0] = readl(pmgr + bb.phy_domain_reg);
	domains_active[1] = readl(pmgr + bb.host_domain_reg);
	if (!domain_ready(domains_active[0]) || !domain_ready(domains_active[1]))
		return -EIO;
	ret = platform_driver_register(&consumer_driver);
	if (ret)
		return ret;
	consumer_registered = true;

	/* AppleUSBHSIC's PHY bring-up, with the node's cfg. */
	power_step = "phy";
	phy_control_before = readl(phy);
	phy_cfg_before = readl(phy + 8);
	phy_touched = true;
	phy_start();
	phy_running = readl(phy);
	phy_cfg_running = readl(phy + 8);

	power_step = "ehci";
	for (i = 0; i < 3; i++)
		ehci_caps[i] = readl(ehci + i * 4);
	n_ports = HCS_N_PORTS(ehci_caps[1]);
	if (ehci_caps[0] != EHCI_CAPLENGTH || bb.port < 1 || bb.port > n_ports)
		return -EPROTO;
	ehci_state(ehci, ehci_initial);
	if ((ehci_initial[0] & 3) || !(ehci_initial[1] & 0x1000) || ehci_initial[2])
		return -EBUSY;
	ehci_valid = true;
	if (link_first)
		hsic_enable();
	ret = hcd_prepare(pdev, ehci);
	if (ret)
		return ret;

	/* HOST_READY, and up to 500 ms for the baseband's DEVICE_READY. */
	power_step = "host_ready";
	host_touched = true;
	ret = gpiod_set_raw_value_cansleep(host_ready_d, 1);
	if (ret)
		return ret;
	if (link_first) {
		/* The baseband powers on while the HCD waits for it. */
		power_step = "enumerate";
		schedule_delayed_work(&radio_work, msecs_to_jiffies(100));
		ret = hcd_enumerate(ehci);
		flush_delayed_work(&radio_work);
		pr_info(DRV_NAME ": %s: link first: radio power %d, enumerate %d, DEVICE_READY %u\n",
			bb.name, radio_result, ret, pin(bb.device_ready) & 1);
		if (radio_result)
			return radio_result;
		if (ret)
			return ret;
		goto enumerated;
	}
	for (i = 0; i < 100; i++) {
		if (pin(bb.device_ready) & 1) {
			device_ready_seen = true;
			break;
		}
		usleep_range(5000, 6000);
	}
	device_ready_ms = i * 5;
	pr_info(DRV_NAME ": %s: DEVICE_READY %s after %u ms; PHY %08x/%08x\n",
		bb.name, device_ready_seen ? "high" : "still low", device_ready_ms,
		phy_running, phy_cfg_running);

	power_step = "enumerate";
	ret = hcd_enumerate(ehci);
	if (ret)
		return ret;
enumerated:
	power_step = "enumerated";
	retained = true;
	pr_info(DRV_NAME ": %s: baseband %04x:%04x on EHCI0 port %u; kept powered until the module is removed\n",
		bb.name, radio_vid, radio_pid, bb.port);
	return 0;
}

/* When the baseband changes boot stage (its ROM starting sbl1), it restarts
 * its end of the HSIC link and raises DEVICE_READY, and the old device stops
 * answering. Take the link down and up again from the host side: the HCD
 * halted and removed, HOST_READY low and the PHY off for off_ms, then the
 * PHY bring-up, HOST_READY, up to 500 ms for DEVICE_READY and a fresh HCD.
 */
/* 0: HOST_READY before the HCD starts, as iOS; else that long after. */
static unsigned int host_ready_delay_ms;
module_param(host_ready_delay_ms, uint, 0600);

static void host_ready_raise(struct work_struct *work)
{
	int i;

	gpiod_set_raw_value_cansleep(host_ready_d, 1);
	for (i = 0; i < 100; i++) {
		if (pin(bb.device_ready) & 1)
			break;
		usleep_range(5000, 6000);
	}
	relink_ready_ms = i * 5;
	pr_info(DRV_NAME ": %s: relink %d: HOST_READY high, DEVICE_READY %s after %u ms; PHY %08x, port %08x\n",
		bb.name, relink_count, i < 100 ? "high" : "low", relink_ready_ms,
		relink_phy, readl(ehci + 0x54 + (bb.port - 1) * 4));
}
static DECLARE_DELAYED_WORK(host_ready_work, host_ready_raise);

static int relink(unsigned int off_ms)
{
	int ret, i;

	relink_step = "state";
	if (!retained || stuck || !ehci_valid)
		return -EINVAL;
	relink_count++;
	relink_ready_before = pin(bb.device_ready) & 1;
	relink_step = "hcd_finish";
	if (!hcd_finish(ehci, ehci_initial)) {
		stuck = true;
		return -EIO;
	}
	/* As AppleUSBHSIC's port off: HOST_READY low, then up to 1 s for the
	 * baseband to follow with DEVICE_READY, then the PHY off.
	 */
	relink_step = "link_down";
	gpiod_set_raw_value_cansleep(host_ready_d, 0);
	for (i = 0; i < 200; i++) {
		if (!(pin(bb.device_ready) & 1))
			break;
		usleep_range(5000, 6000);
	}
	relink_dr_low_ms = i < 200 ? i * 5 : -1;
	pr_info(DRV_NAME ": %s: relink %d: HOST_READY low, DEVICE_READY %s\n",
		bb.name, relink_count + 1, i < 200 ? "followed" : "stayed high for 1 s");
	writel(readl(phy) | 7, phy);
	msleep(off_ms);
	relink_step = "phy";
	phy_start();
	relink_phy = readl(phy);
	relink_step = "hsic_ports";
	hsic_enable();
	/* iOS raises HOST_READY before it powers the port. */
	if (!host_ready_delay_ms)
		host_ready_raise(NULL);
	relink_step = "hcd_prepare";
	radio_vid = radio_pid = radio_speed = 0;
	ret = hcd_prepare(pdev, ehci);
	if (ret)
		return ret;
	/* The baseband signals its HSIC connect when HOST_READY rises, so the
	 * port must already be powered and watching: HOST_READY goes high from
	 * a work item once the HCD has started, while hcd_enumerate() waits.
	 */
	relink_step = "enumerate";
	if (host_ready_delay_ms)
		schedule_delayed_work(&host_ready_work, msecs_to_jiffies(host_ready_delay_ms));
	ret = hcd_enumerate(ehci);
	cancel_delayed_work_sync(&host_ready_work);
	gpiod_set_raw_value_cansleep(host_ready_d, 1);
	relink_step = ret ? "enumerate failed" : "enumerated";
	pr_info(DRV_NAME ": %s: relink %d: %s %04x:%04x (%d)\n", bb.name,
		relink_count, relink_step, radio_vid, radio_pid, ret);
	return ret;
}

static int relink_set(const char *val, const struct kernel_param *kp)
{
	unsigned int off_ms;
	int ret = kstrtouint(val, 0, &off_ms);

	if (ret)
		return ret;
	if (off_ms > 5000)
		return -ERANGE;
	mutex_lock(&relink_lock);
	relink_result = relink(off_ms);
	mutex_unlock(&relink_lock);
	return 0;
}
static const struct kernel_param_ops relink_ops = { .set = relink_set };
module_param_cb(relink, &relink_ops, NULL, 0200);

static int __init baseband_init(void)
{
	void __iomem *dom = NULL, *ehci_regs = NULL;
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
		pin_cfg[i] = pin(pins[i]);
	pmu_result = acquire_pmu() ?: read_pmu(&pmu_power, &pmu_ldo);
	if (pmic)
		put_device(pmic);
	pmic = NULL;
	pmu_map = NULL;

	/* The PHY and EHCI registers answer only with their domains on: a read
	 * of a gated block can stall the bus, so nothing powers one up just to
	 * look, and they are read only when something else already has.
	 */
	domains_on = domain_on(phy_domain) && domain_on(host_domain);
	if (domains_on) {
		dom = ioremap(bb.phy_base, 0x10);
		ehci_regs = ioremap(bb.ehci_base, 0x100);
		if (!dom || !ehci_regs) {
			result = -ENOMEM;
			goto out;
		}
		phy_control = readl(dom);
		phy_cfg = readl(dom + 8);
		for (i = 0; i < 3; i++)
			ehci_caps[i] = readl(ehci_regs + i * 4);
		ehci_cmd = readl(ehci_regs + 0x10);
		ehci_sts = readl(ehci_regs + 0x14);
		ehci_cfgflag = readl(ehci_regs + 0x50);
		n_ports = HCS_N_PORTS(ehci_caps[1]);
		for (i = 0; i < n_ports && i < ARRAY_SIZE(portsc); i++)
			portsc[i] = readl(ehci_regs + 0x54 + i * 4);
	}
	result = 0;
	pr_info(DRV_NAME ": %s: EHCI %#llx port %u, HSIC PHY %#llx; domains phy=%08x host=%08x; PMU power=%02x ldo=%02x (%d)\n",
		bb.name, bb.ehci_base, bb.port, bb.phy_base, phy_domain, host_domain,
		pmu_power, pmu_ldo, pmu_result);
	pr_info(DRV_NAME ": pins host_ready=%08x device_ready=%08x radio_on=%08x reset=%08x reset_detect=%08x\n",
		pin_cfg[0], pin_cfg[1], pin_cfg[2], pin_cfg[3], pin_cfg[4]);

	if (power_on) {
		power_result = power_up();
		pr_info(DRV_NAME ": %s: power-on %s at step %s (%d)\n", bb.name,
			power_result ? "failed" : "done", power_step, power_result);
		if (power_result)
			power_down();
	}
out:
	if (ehci_regs)
		iounmap(ehci_regs);
	if (dom)
		iounmap(dom);
	/* Stays loaded, so its status can be read. */
	return 0;
}

static void __exit baseband_exit(void)
{
	mutex_lock(&relink_lock);
	cancel_delayed_work_sync(&host_ready_work);
	cancel_delayed_work_sync(&radio_work);
	if (retained)
		power_down();
	if (stuck)
		pr_err(DRV_NAME ": unloading with the baseband's owner stuck; reboot to recover\n");
	if (ehci)
		iounmap(ehci);
	if (phy)
		iounmap(phy);
	if (gpio)
		iounmap(gpio);
	if (pmgr)
		iounmap(pmgr);
	of_node_put(bb.phy_np);
	of_node_put(bb.pmu_np);
	mutex_unlock(&relink_lock);
}

module_init(baseband_init);
module_exit(baseband_exit);
MODULE_DESCRIPTION("Apple A7 HSIC baseband (MDM9615) owner");
MODULE_LICENSE("GPL");
