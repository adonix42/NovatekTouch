/*
 * WinNovatekTouch.c - Mainline-grade Interrupt-Driven Novatek NT36532E GENI SPI
 * Multi-Touch THP HIDClass Minidriver for Xiaomi Pad 6S Pro (sheng, 30480x20320).
 *
 * Architecture (ZERO polling):
 *   - Registers as a real Windows HIDClass minidriver (DevicesArePolled = FALSE).
 *   - Connects hardware IRQ via IoConnectInterruptEx (GPIO 25 / QUP1 SPI).
 *   - Uses full NvtProtocol (nvt_identify, nvt_start_scanning, nvt_peek_frame_header,
 *     nvt_read_frame, nvt_frame_matrix) over QUP1 GENI SPI.
 *   - Processes 40x60 capacitance matrix via NvtTouchCore (adaptive low-pass,
 *     palm rejection, 12-slot tracking) and emits full 10-contact parallel
 *     Windows Precision Touchscreen HID reports on hardware IRQ.
 */
#include "win_hid_irq.h"
#include "sm8550_mmio.h"
#include "sm8550_tlmm.h"
#include "sm8550_qup_clocks.h"
#include "win_file_log.h"
#include "GeniSpi.h"
#include "SmmuBypass.h"
#include "TouchBoard.h"
#include "NvtProtocol.h"
#include "NvtTouchCore.h"

#define NVT_DMA_BYTES           (64U * 1024U)
#define NVT_WRAPPER_SIZE        0x2000U
#define NVT_FIRMWARE_TAG        0x46544E57U

/* The controller has no idle timeout: after the first touch it streams THP
 * frames at ~121 Hz until the host sends the doze command.  Once the touch
 * core has no active/held slots for this many frames (~1 s at 121 Hz), send
 * cmd 0x01 0x02 (the same command the firmware bring-up uses) and let the IC
 * wake by itself on the next touch. */
#define NVT_IDLE_DOZE_FRAMES              120U
#define NVT_STATS_LOG_TICKS               30U
#define NVT_IRQSTORM_IRQ_THRESHOLD        2000U
#define NVT_IRQSTORM_FRAME_THRESHOLD      10U

#define NVT_VENDOR_ID           0x0603U
#define NVT_PRODUCT_ID          0x3653U
#define NVT_REPORT_ID_TOUCH     0x01U
#define NVT_REPORT_ID_MAX_CNT   0x02U
#define NVT_REPORT_ID_THQA      0x03U
#define IO_KEYBOARD_INCREMENT   6
#define NVT_MAX_REPORT_CONTACTS 10U

#pragma pack(push, 1)
typedef struct _NVT_HID_CONTACT {
    uint8_t  flags;         /* bit 0 = tip switch, bit 1 = in-range, bit 2 = confidence */
    uint8_t  contact_id;
    uint16_t x;             /* 0 .. 30479 */
    uint16_t y;             /* 0 .. 20319 */
} NVT_HID_CONTACT;

typedef struct _NVT_HID_TOUCH_REPORT {
    uint8_t         report_id;
    NVT_HID_CONTACT contacts[NVT_MAX_REPORT_CONTACTS];
    uint16_t        scan_time;      /* 100 us units (Usage 0x56) */
    uint8_t         contact_count;  /* 0 .. 10 (Usage 0x54) */
} NVT_HID_TOUCH_REPORT;
#pragma pack(pop)

_Static_assert(sizeof(NVT_HID_TOUCH_REPORT) == 64U, "NVT_HID_TOUCH_REPORT size mismatch");

static const uint8_t g_NvtThqaBlob[256] = {
    0xFC, 0x28, 0xFE, 0x84, 0x40, 0xCB, 0x9A, 0x87, 0x0D, 0xBE, 0x57, 0x3C, 0xB6, 0x70, 0x09, 0x88,
    0x07, 0x97, 0x2D, 0x2B, 0xE3, 0x38, 0x34, 0xB6, 0x6C, 0xED, 0xB0, 0xF7, 0xE5, 0x9C, 0xF6, 0xC2,
    0x2E, 0x84, 0x1B, 0xE8, 0xB4, 0x51, 0x78, 0x43, 0x1F, 0x28, 0x4B, 0x7C, 0x2D, 0x53, 0xAF, 0xFC,
    0x47, 0x70, 0x1B, 0x59, 0x6F, 0x74, 0x43, 0xC4, 0xF3, 0x47, 0x18, 0x53, 0x1A, 0xA2, 0xA1, 0x71,
    0xC7, 0x95, 0x0E, 0x31, 0x55, 0x21, 0xD3, 0xB5, 0x1E, 0xE9, 0x0C, 0xBA, 0xEC, 0xB8, 0x89, 0x19,
    0x3E, 0xB3, 0xAF, 0x75, 0x81, 0x9D, 0x53, 0xB9, 0x41, 0x57, 0xF4, 0x6D, 0x39, 0x25, 0x29, 0x7C,
    0x87, 0xD9, 0xB4, 0x98, 0x45, 0x7D, 0xA7, 0x26, 0x9C, 0x65, 0x3B, 0x85, 0x68, 0x89, 0xD7, 0x3B,
    0xBD, 0xFF, 0x14, 0x67, 0xF2, 0x2B, 0xF0, 0x2A, 0x41, 0x54, 0xF0, 0xFD, 0x2C, 0x66, 0x7C, 0xF8,
    0xC0, 0x8F, 0x33, 0x13, 0x03, 0xF1, 0xD3, 0xC1, 0x0B, 0x89, 0xD9, 0x1B, 0x62, 0xCD, 0x51, 0xB7,
    0x80, 0xB8, 0xAF, 0x3A, 0x10, 0xC1, 0x8A, 0x5B, 0xE8, 0x8A, 0x56, 0xF0, 0x8C, 0xAA, 0xFA, 0x35,
    0xE9, 0x42, 0xC4, 0xD8, 0x55, 0xC3, 0x38, 0xCC, 0x2B, 0x53, 0x5C, 0x69, 0x52, 0xD5, 0xC8, 0x73,
    0x02, 0x38, 0x7C, 0x73, 0xB6, 0x41, 0xE7, 0xFF, 0x05, 0xD8, 0x2B, 0x79, 0x9A, 0xE2, 0x34, 0x60,
    0x8F, 0xA3, 0x32, 0x1F, 0x09, 0x78, 0x62, 0xBC, 0x80, 0xE3, 0x0F, 0xBD, 0x65, 0x20, 0x08, 0x13,
    0xC1, 0xE2, 0xEE, 0x53, 0x2D, 0x86, 0x7E, 0xA7, 0x5A, 0xC5, 0xD3, 0x7D, 0x98, 0xBE, 0x31, 0x48,
    0x1F, 0xFB, 0xDA, 0xAF, 0xA2, 0xA8, 0x6A, 0x89, 0xD6, 0xBF, 0xF2, 0xD3, 0x32, 0x2A, 0x9A, 0xE4,
    0xCF, 0x17, 0xB7, 0xB8, 0xF4, 0xE1, 0x33, 0x08, 0x24, 0x8B, 0xC4, 0x43, 0xA5, 0xE5, 0x24, 0xC2
};

#define HID_FINGER_ITEM \
    0x05, 0x0D, 0x09, 0x22, 0xA1, 0x02, \
    0x09, 0x42, 0x15, 0x00, 0x25, 0x01, 0x35, 0x00, 0x45, 0x01, 0x75, 0x01, 0x95, 0x01, 0x81, 0x02, \
    0x09, 0x32, 0x81, 0x02, \
    0x09, 0x47, 0x81, 0x02, \
    0x75, 0x05, 0x95, 0x01, 0x81, 0x03, \
    0x09, 0x51, 0x15, 0x00, 0x26, 0xFF, 0x00, 0x35, 0x00, 0x46, 0xFF, 0x00, 0x75, 0x08, 0x95, 0x01, 0x81, 0x02, \
    0x05, 0x01, 0x55, 0x0E, 0x65, 0x11, /* Generic Desktop, UnitExp -2, SI Linear (0.1 mm) */ \
    0x09, 0x30, 0x15, 0x00, 0x26, 0x0F, 0x77, 0x35, 0x00, 0x46, 0x4B, 0x0A, 0x75, 0x10, 0x95, 0x01, 0x81, 0x02, /* X: 0..30479, 263.5 mm */ \
    0x09, 0x31, 0x15, 0x00, 0x26, 0x5F, 0x4F, 0x35, 0x00, 0x46, 0xDD, 0x06, 0x75, 0x10, 0x95, 0x01, 0x81, 0x02, /* Y: 0..20319, 175.7 mm */ \
    0x55, 0x00, 0x65, 0x00, \
    0xC0

static const uint8_t g_NvtHidReportDesc[] = {
    0x05, 0x0D,             /* Usage Page (Digitizers) */
    0x09, 0x04,             /* Usage (Touch Screen) */
    0xA1, 0x01,             /* Collection (Application) */
    0x85, NVT_REPORT_ID_TOUCH,
    HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM,
    HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM, HID_FINGER_ITEM,
    0x05, 0x0D,             /*   Usage Page (Digitizers) */
    0x55, 0x0C,             /*   Unit Exponent (-4 => 100 us) */
    0x66, 0x01, 0x10,       /*   Unit (Seconds) */
    0x47, 0xFF, 0xFF, 0x00, 0x00, /* Physical Maximum (65535) */
    0x27, 0xFF, 0xFF, 0x00, 0x00, /* Logical Maximum (65535) */
    0x75, 0x10,             /*   Report Size (16) */
    0x95, 0x01,             /*   Report Count (1) */
    0x09, 0x56,             /*   Usage (Scan Time) */
    0x81, 0x02,             /*   Input (Data,Var,Abs) */
    0x55, 0x00,             /*   Unit Exponent (0) */
    0x65, 0x00,             /*   Unit (None) */
    0x09, 0x54,             /*   Usage (Contact Count) */
    0x15, 0x00, 0x25, NVT_MAX_REPORT_CONTACTS,
    0x35, 0x00, 0x45, NVT_MAX_REPORT_CONTACTS,
    0x75, 0x08, 0x95, 0x01,
    0x81, 0x02,             /*   Input (Data,Var,Abs) */
    /* Feature Report 0x02: Contact Count Maximum */
    0x85, NVT_REPORT_ID_MAX_CNT,
    0x09, 0x55,             /*   Usage (Contact Count Maximum) */
    0x15, 0x00, 0x25, NVT_MAX_REPORT_CONTACTS,
    0x75, 0x08, 0x95, 0x01,
    0xB1, 0x02,             /*   Feature (Data,Var,Abs) */
    /* Feature Report 0x03: Windows Touchscreen THQA Certification Blob */
    0x85, NVT_REPORT_ID_THQA,
    0x06, 0x00, 0xFF,       /*   Usage Page (Vendor Defined 0xFF00) */
    0x09, 0xC5,             /*   Usage (0xC5) */
    0x15, 0x00, 0x26, 0xFF, 0x00,
    0x75, 0x08, 0x96, 0x00, 0x01, /* Report Count (256) */
    0xB1, 0x02,             /*   Feature (Data,Var,Abs) */
    0xC0
};

static const HID_DESCRIPTOR g_NvtHidDesc = {
    sizeof(HID_DESCRIPTOR), 0x21, 0x0100, 0x00, 0x01,
    { { 0x22, (USHORT)sizeof(g_NvtHidReportDesc) } }
};

typedef struct _NVT_DEV_EXT {
    volatile void *gcc_va;
    volatile void *tlmm_va;
    volatile void *gicd_va;
    volatile void *spi_va;
    volatile void *wrapper_va;
    uint8_t       *dma_buffer;
    struct geni_spi spi;
    PKINTERRUPT    irq_obj;
    KDPC           irq_dpc;
    KEVENT         input_ev;
    PVOID          input_thread;
    HID_READ_SLOT  read;
    volatile ULONG work_pending;
    struct nvt_bus  bus;
    struct nvt_chip chip;
    struct nvt_fw_info fw_info;
    struct nvt_touch_core *core;
    uint8_t       *scratch_buf;
    uint8_t       *rx_buf;
    uint8_t       *frame_buf;
    int16_t       *matrix_buf;
    unsigned       last_counter;
    ULONG          idle_frames;
    ULONG          idle_doze_count;
    BOOLEAN        touch_seen;
    BOOLEAN        dozed;
    ULONG          dup_drained_count;
    BOOLEAN        dup_drained;
    ULONG          wd_stats_ticks;
    unsigned       diag_frames;
    int            prev_count;
    NVT_HID_CONTACT prev_contacts[NVT_MAX_REPORT_CONTACTS];
    volatile LONG  in_d3;
    volatile LONG  stopping;
    volatile LONG  release_pending;
    volatile LONG  resume_pending;
    volatile LONG  wd_pending;
    volatile ULONG irq_count;
    volatile ULONG frame_count;
    volatile ULONG spi_err_count;
    volatile ULONG stray_isr_count;
    volatile ULONG gic_heal_count;
    volatile uint32_t last_stray_pin;
    volatile uint32_t last_stray_cfg;
    uint32_t       saved_gic_prio;
    ULONG          wd_alive_logs;
    ULONG          consec_err;
    KEVENT         stop_ev;
    PVOID          wd_thread;
} NVT_DEV_EXT;

static NVT_DEV_EXT *get_ext(PDEVICE_OBJECT Dev) {
    HID_DEVICE_EXTENSION *h = (HID_DEVICE_EXTENSION *)Dev->DeviceExtension;
    return (NVT_DEV_EXT *)h->MiniDeviceExtension;
}

static volatile void *nvt_map(uint64_t address, size_t size) {
    PHYSICAL_ADDRESS physical = { .QuadPart = (LONGLONG)address };
    return MmMapIoSpace(physical, size, MmNonCached);
}

static uint32_t nvt_reg_read(void *ctx, unsigned offset) {
    return mmio_read32(ctx, offset);
}

static void nvt_reg_write(void *ctx, unsigned offset, uint32_t value) {
    mmio_write32(ctx, offset, value);
}

static void nvt_win_delay_us(void *ctx, unsigned us) {
    (void)ctx;
    if (us >= 1000U) {
        LARGE_INTEGER interval;
        interval.QuadPart = -(LONGLONG)us * 10LL; /* microseconds -> 100 ns units */
        (void)KeDelayExecutionThread(KernelMode, FALSE, &interval);
    } else {
        KeStallExecutionProcessor(us);
    }
}

static int nvt_win_spi_xfer(void *ctx, const uint8_t *tx, uint8_t *rx, size_t len) {
    NVT_DEV_EXT *ext = (NVT_DEV_EXT *)ctx;
    return geni_spi_transfer(&ext->spi, tx, rx, len, 0) == 0 ? 0 : NVT_ERR_BUS;
}

static void nvt_win_delay_ms(void *ctx, unsigned ms) {
    (void)ctx;
    ws_sleep_ms(ms);
}

static void nvt_cache_range(void *p, size_t len, int op) {
    uint64_t ctr = 0;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    size_t line = (size_t)4U << ((ctr >> 16) & 15U);
    uintptr_t a = (uintptr_t)p & ~(line - 1U);
    uintptr_t end = (uintptr_t)p + len;
    for (; a < end; a += line) {
        if (op == 0)      __asm__ volatile("dc cvac, %0"  :: "r"(a) : "memory");
        else if (op == 1) __asm__ volatile("dc civac, %0" :: "r"(a) : "memory");
        else              __asm__ volatile("dc ivac, %0"  :: "r"(a) : "memory");
    }
    __asm__ volatile("dsb sy" ::: "memory");
}
static void nvt_dma_clean(void *ctx, void *p, size_t len)      { (void)ctx; nvt_cache_range(p, len, 0); }
static void nvt_dma_clean_inval(void *ctx, void *p, size_t len){ (void)ctx; nvt_cache_range(p, len, 1); }
static void nvt_dma_inval(void *ctx, void *p, size_t len)      { (void)ctx; nvt_cache_range(p, len, 2); }

static BOOLEAN nvt_prepare_dma(NVT_DEV_EXT *ext) {
    PHYSICAL_ADDRESS zero = { .QuadPart = 0 };
    PHYSICAL_ADDRESS highest = { .QuadPart = 0xFFFFFFFFLL };
    /* Match TouchProbe.cpp: Normal Cached RAM + explicit dc cvac/civac/ivac behind SMMU bypass bank */
    ext->dma_buffer = MmAllocateContiguousMemorySpecifyCache(2U * NVT_DMA_BYTES,
                                                             zero, highest, zero, MmCached);
    if (!ext->dma_buffer)
        return FALSE;

    uint64_t physical = (uint64_t)MmGetPhysicalAddress(ext->dma_buffer).QuadPart;
    volatile void *smmu = nvt_map(TB_APPS_SMMU_BASE, TB_APPS_SMMU_SIZE);
    if (!physical || !smmu) {
        if (smmu)
            MmUnmapIoSpace((PVOID)smmu, TB_APPS_SMMU_SIZE);
        return FALSE;
    }

    struct smmu_io io = { (void *)smmu, nvt_reg_read, nvt_reg_write };
    struct smmu_plan plan = smmu_plan_bypass(&io, TB_QUP_SMMU_SID, physical, 2U * NVT_DMA_BYTES);
    const char *error = smmu_configure_bypass(&io, &plan, TB_QUP_SMMU_SID);
    MmUnmapIoSpace((PVOID)smmu, TB_APPS_SMMU_SIZE);
    if (error)
        return FALSE;

    ext->spi.use_dma = 1;
    ext->spi.dma.ctx = ext;
    ext->spi.dma.tx_virt = ext->dma_buffer;
    ext->spi.dma.rx_virt = ext->dma_buffer + NVT_DMA_BYTES;
    ext->spi.dma.tx_phys = physical;
    ext->spi.dma.rx_phys = physical + NVT_DMA_BYTES;
    ext->spi.dma.size = NVT_DMA_BYTES;
    ext->spi.dma.clean = nvt_dma_clean;
    ext->spi.dma.clean_inval = nvt_dma_clean_inval;
    ext->spi.dma.inval = nvt_dma_inval;
    return TRUE;
}

static BOOLEAN nvt_vote_qup1_and_pins(NVT_DEV_EXT *ext) {
    static const uint32_t halts[] = {
        SM8550_GCC_QUP1_CORE2X_CBCR, SM8550_GCC_QUP1_CORE_CBCR,
        SM8550_GCC_QUP1_M_AHB_CBCR, SM8550_GCC_QUP1_S_AHB_CBCR, SM8550_GCC_QUP1_S4_CBCR
    };
    const uint32_t vote = SM8550_GCC_QUP1_CORE_2X_BIT | SM8550_GCC_QUP1_CORE_BIT |
                          SM8550_GCC_QUP1_M_AHB_BIT | SM8550_GCC_QUP1_S_AHB_BIT | SM8550_GCC_QUP1_S4_BIT;
    if (!ext->gcc_va || !ext->tlmm_va)
        return FALSE;
    if (!geni_vote_clocks(ext->gcc_va, SM8550_GCC_VOTE_1, vote, halts, 5))
        return FALSE;
    for (uint32_t pin = SHENG_GPIO_TOUCH_SPI_MISO; pin <= SHENG_GPIO_TOUCH_SPI_CS; ++pin)
        sm8550_gpio_cfg(ext->tlmm_va, pin, 1, 2, TLMM_PULL_NONE, FALSE);
    sm8550_gpio_cfg(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 0, 0, TLMM_PULL_NONE, FALSE);
    return TRUE;
}

static BOOLEAN nvt_reinit_spi_hw(NVT_DEV_EXT *ext) {
    if (!ext->spi_va || !ext->wrapper_va || !ext->gcc_va)
        return FALSE;
    if (geni_spi_init(&ext->spi))
        return FALSE;
    uint64_t rates[TB_DFS_LEVELS];
    for (unsigned level = 0; level < TB_DFS_LEVELS; ++level) {
        uint32_t cfg = mmio_read32(ext->gcc_va, TB_S4_RCG + TB_RCG_PERF_CFG(level));
        uint32_t m = mmio_read32(ext->gcc_va, TB_S4_RCG + TB_RCG_PERF_M(level));
        uint32_t n = mmio_read32(ext->gcc_va, TB_S4_RCG + TB_RCG_PERF_N(level));
        rates[level] = tb_dfs_level_hz(cfg, m, n);
    }
    struct tb_clock_choice choice = {0};
    return tb_choose_clock(rates, TB_DFS_LEVELS, ext->spi.oversampling, TB_SPI_DEFAULT_HZ, &choice) == 0
        && geni_spi_set_clock(&ext->spi, TB_SPI_DEFAULT_HZ, (unsigned)choice.sclk_hz, choice.level) == 0
        && geni_spi_setup(&ext->spi, TB_SPI_MODE, 0) == 0;
}

static BOOLEAN nvt_prepare_spi(NVT_DEV_EXT *ext) {
    ext->spi_va = nvt_map(TB_SE_BASE, TB_SE_SIZE);
    ext->wrapper_va = nvt_map(TB_QUP_WRAPPER_BASE, NVT_WRAPPER_SIZE);
    if (!ext->spi_va || !ext->wrapper_va)
        return FALSE;

    ext->spi = (struct geni_spi){0};
    ext->spi.se = (struct geni_io){ (void *)ext->spi_va, nvt_reg_read, nvt_reg_write, nvt_win_delay_us };
    ext->spi.wrapper = (struct geni_io){ (void *)ext->wrapper_va, nvt_reg_read, nvt_reg_write, nvt_win_delay_us };
    ext->spi.poll_limit = 100000;
    ext->spi.poll_only = 1;
    if (geni_spi_read_info(&ext->spi) || ext->spi.info.protocol != GENI_PROTO_SPI)
        return FALSE;
    if (ext->spi.info.fifo_disabled && !nvt_prepare_dma(ext))
        return FALSE;
    return nvt_reinit_spi_hw(ext);
}

static NTSTATUS nvt_load_firmware(NVT_DEV_EXT *ext) {
    static const WCHAR path[] = L"\\SystemRoot\\System32\\drivers\\novatek_nt36532_n81a_fw_csot.bin";
    uint8_t *image;
    size_t size;
    NTSTATUS status = ws_read_file_alloc(path, NVT_FIRMWARE_TAG, &image, &size);
    if (!NT_SUCCESS(status))
        return status;

    struct nvt_fw firmware;
    int result = nvt_fw_parse(&firmware, image, size);
    if (!result)
        result = nvt_identify(&ext->chip);
    if (!result) {
        ext->chip.reset_retries = 60;
        result = nvt_download_firmware(&ext->chip, &firmware);
    }
    ExFreePoolWithTag(image, NVT_FIRMWARE_TAG);
    if (result)
        return STATUS_UNSUCCESSFUL;

    result = nvt_start_scanning(&ext->chip, &ext->fw_info);
    return result == 0 || result == NVT_ERR_FW ? STATUS_SUCCESS : STATUS_UNSUCCESSFUL;
}

static void nvt_append_i32(char *dst, size_t *pos, size_t cap, int v) {
    char tmp[16];
    size_t n = 0;
    if (v < 0) {
        if (*pos + 1 < cap) dst[(*pos)++] = '-';
        v = -v;
    }
    if (v == 0) tmp[n++] = '0';
    else while (v > 0 && n < sizeof(tmp)) { tmp[n++] = (char)('0' + (v % 10)); v /= 10; }
    while (n > 0 && *pos + 1 < cap) dst[(*pos)++] = tmp[--n];
}

static void nvt_append_str(char *dst, size_t *pos, size_t cap, const char *s) {
    while (*s && *pos + 1 < cap) dst[(*pos)++] = *s++;
}

static void nvt_append_hex32(char *dst, size_t *pos, size_t cap, uint32_t v) {
    static const char hx[] = "0123456789ABCDEF";
    nvt_append_str(dst, pos, cap, "0x");
    for (int sh = 28; sh >= 0; sh -= 4) {
        if (*pos + 1 < cap) dst[(*pos)++] = hx[(v >> sh) & 0xFU];
    }
}

static void NvtLogStats(NVT_DEV_EXT *ext) {
    char line[224];
    size_t pos = 0;
    nvt_append_str(line, &pos, sizeof(line), "NvtStats irq=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " frm=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->frame_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " err=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->spi_err_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " idle=");
    nvt_append_i32(line, &pos, sizeof(line), (int)ext->idle_frames);
    nvt_append_str(line, &pos, sizeof(line), " doze=");
    nvt_append_i32(line, &pos, sizeof(line), (int)ext->idle_doze_count);
    nvt_append_str(line, &pos, sizeof(line), " dozed=");
    nvt_append_i32(line, &pos, sizeof(line), ext->dozed ? 1 : 0);
    nvt_append_str(line, &pos, sizeof(line), " dup=");
    nvt_append_i32(line, &pos, sizeof(line), (int)ext->dup_drained_count);
    nvt_append_str(line, &pos, sizeof(line), "\r\n");
    line[pos] = 0;
    ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
}

static BOOLEAN NvtHasHeldContacts(NVT_DEV_EXT *ext) {
    if (!ext->core)
        return FALSE;
    for (unsigned s = 0; s < NVT_SLOTS; ++s) {
        if (ext->core->slots[s].active)
            return TRUE;
    }
    return FALSE;
}

/* No touch for ~1 s: send the same "enter doze" command that firmware init
 * uses.  Do NOT write 0x113718=120 here; that makes the chip emit one frame
 * per doze period instead of staying quiet.  The IC wakes by itself on the
 * next touch (the next IRQ makes NvtReadFrame clear dozed). */
static void NvtIdleDozeTick(NVT_DEV_EXT *ext) {
    if (!ext->touch_seen)
        return;
    if (__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE) ||
        __atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE))
        return;
    if (++ext->idle_frames < NVT_IDLE_DOZE_FRAMES)
        return;
    ext->idle_frames = 0U;
    if (nvt_set_custom_cmd(&ext->chip, 0x01, 0x02) == 0) {
        ext->dozed = TRUE;
        ext->idle_doze_count++;
    }
}

static VOID NvtReadFrame(NVT_DEV_EXT *ext) {
    uint8_t peek[NVT_THP_PEEK_LEN];
    if (nvt_peek_frame_header(&ext->chip, peek) != 0) {
        __atomic_fetch_add(&ext->spi_err_count, 1U, __ATOMIC_RELAXED);
        if (++ext->consec_err == 20U) {
            ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtRecover: 20x spi_err -> re-start scanning\r\n");
            (void)nvt_start_scanning(&ext->chip, &ext->fw_info);
            ext->last_counter = UINT32_MAX;
            ext->consec_err = 0U;
        }
        return;
    }
    if (!nvt_peek_valid(peek)) {
        if (++ext->consec_err == 20U) {
            ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtRecover: 20x bad_peek -> re-start scanning\r\n");
            (void)nvt_start_scanning(&ext->chip, &ext->fw_info);
            ext->last_counter = UINT32_MAX;
            ext->consec_err = 0U;
        }
        return;
    }
    unsigned cnt = nvt_peek_counter(peek);
    unsigned ptype = nvt_peek_type(peek);
    if (cnt == ext->last_counter) {
        /* A duplicate-counter IRQ can still mean the controller is waiting for
         * the event buffer to be consumed.  Drain one full frame per counter
         * (and discard it) instead of leaving the shared GSIV 240 line latched. */
        if (!ext->dup_drained) {
            if (nvt_read_frame(&ext->chip, ext->frame_buf) == 0) {
                ext->dup_drained = TRUE;
                ext->dup_drained_count++;
            } else {
                __atomic_fetch_add(&ext->spi_err_count, 1U, __ATOMIC_RELAXED);
            }
        }
        return;
    }
    ext->dup_drained = FALSE;
    if (ptype != 2U && ptype != 4U) {
        ext->last_counter = cnt;
        return;
    }
    if (nvt_read_frame(&ext->chip, ext->frame_buf) != 0) {
        __atomic_fetch_add(&ext->spi_err_count, 1U, __ATOMIC_RELAXED);
        return;
    }
    if (!nvt_frame_header_valid(ext->frame_buf)) return;
    ext->consec_err = 0U;
    ext->last_counter = cnt;
    ext->dozed = FALSE; /* any frame means the controller is awake */
    __atomic_fetch_add(&ext->frame_count, 1U, __ATOMIC_RELAXED);

    /* Match xiaomi-sheng-thp: drop non-2/4 frames and 0x1d stylus-header frames */
    unsigned ftype = nvt_frame_type(ext->frame_buf);
    unsigned dtype = ext->frame_buf[NVT_THP_HEADER_LEN + 0x38U];
    if (ftype != 2U && ftype != 4U) return;
    if (dtype == 0x1DU) {
        if (ext->diag_frames < 30U) {
            ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "DROP dt=0x1d stylus frame\r\n");
            ext->diag_frames++;
        }
        return;
    }
    nvt_frame_matrix(ext->frame_buf, ext->matrix_buf);

    int mn = ext->matrix_buf[0], mx = ext->matrix_buf[0];
    for (int q = 1; q < NVT_NODES; q++) {
        if (ext->matrix_buf[q] < mn) mn = ext->matrix_buf[q];
        if (ext->matrix_buf[q] > mx) mx = ext->matrix_buf[q];
    }
    /* Real NT36532E capacitance matrix is centered near ~10000; reject non-matrix / corrupt frames */
    if (mn < 0 || mx > 25000) {
        if (ext->diag_frames < 30U) {
            char line[128];
            size_t pos = 0;
            nvt_append_str(line, &pos, sizeof(line), "DROP bad_mat t=");
            nvt_append_i32(line, &pos, sizeof(line), (int)ftype);
            nvt_append_str(line, &pos, sizeof(line), " dt=");
            nvt_append_i32(line, &pos, sizeof(line), (int)dtype);
            nvt_append_str(line, &pos, sizeof(line), " mn=");
            nvt_append_i32(line, &pos, sizeof(line), mn);
            nvt_append_str(line, &pos, sizeof(line), " mx=");
            nvt_append_i32(line, &pos, sizeof(line), mx);
            nvt_append_str(line, &pos, sizeof(line), "\r\n");
            line[pos] = 0;
            ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
            ext->diag_frames++;
        }
        return;
    }

    struct nvt_contact contacts[NVT_SLOTS];
    int n = nvt_touch_process(ext->core, ext->matrix_buf, ftype, contacts, NVT_SLOTS);
    if (ext->diag_frames < 8U || (n > 0 && ext->diag_frames < 30U)) {
        char line[192];
        size_t pos = 0;
        nvt_append_str(line, &pos, sizeof(line), "F#");
        nvt_append_i32(line, &pos, sizeof(line), (int)ext->diag_frames);
        nvt_append_str(line, &pos, sizeof(line), " t=");
        nvt_append_i32(line, &pos, sizeof(line), (int)ftype);
        nvt_append_str(line, &pos, sizeof(line), " dt=");
        nvt_append_i32(line, &pos, sizeof(line), (int)dtype);
        nvt_append_str(line, &pos, sizeof(line), " ref=");
        nvt_append_i32(line, &pos, sizeof(line), ext->core->have_reference);
        nvt_append_str(line, &pos, sizeof(line), " mn=");
        nvt_append_i32(line, &pos, sizeof(line), mn);
        nvt_append_str(line, &pos, sizeof(line), " mx=");
        nvt_append_i32(line, &pos, sizeof(line), mx);
        nvt_append_str(line, &pos, sizeof(line), " n=");
        nvt_append_i32(line, &pos, sizeof(line), n);
        for (int k = 0; k < n && k < 3; k++) {
            nvt_append_str(line, &pos, sizeof(line), " [");
            nvt_append_i32(line, &pos, sizeof(line), contacts[k].tracking_id);
            nvt_append_str(line, &pos, sizeof(line), ":");
            nvt_append_i32(line, &pos, sizeof(line), contacts[k].x);
            nvt_append_str(line, &pos, sizeof(line), ",");
            nvt_append_i32(line, &pos, sizeof(line), contacts[k].y);
            nvt_append_str(line, &pos, sizeof(line), " p=");
            nvt_append_i32(line, &pos, sizeof(line), contacts[k].peak);
            nvt_append_str(line, &pos, sizeof(line), "]");
        }
        nvt_append_str(line, &pos, sizeof(line), "\r\n");
        line[pos] = 0;
        ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
        ext->diag_frames++;
    }
    if (n < 0) return;
    if (n > 0) {
        ext->touch_seen = TRUE;
        ext->idle_frames = 0U;
        ext->dozed = FALSE;
    } else if (!NvtHasHeldContacts(ext)) {
        /* All slots are released: count no-contact frames and command doze
         * after NVT_IDLE_DOZE_FRAMES (~1 s at 121 fps). */
        NvtIdleDozeTick(ext);
    } else {
        ext->idle_frames = 0U;
    }
    if (n > (int)NVT_MAX_REPORT_CONTACTS) n = (int)NVT_MAX_REPORT_CONTACTS;

    /* Build WHLK-compliant parallel report: active contacts (Tip=1) + lifted previous contacts (Tip=0) */
    NVT_HID_TOUCH_REPORT rep_local;
    for (size_t i = 0; i < sizeof(rep_local); i++) ((uint8_t *)&rep_local)[i] = 0;
    rep_local.report_id = NVT_REPORT_ID_TOUCH;
    rep_local.scan_time = hid_scan_time_100us();
    int out_n = 0;

    for (int i = 0; i < n && out_n < (int)NVT_MAX_REPORT_CONTACTS; i++) {
        int cx = contacts[i].x < 0 ? 0 : (contacts[i].x > 30479 ? 30479 : contacts[i].x);
        int cy = contacts[i].y < 0 ? 0 : (contacts[i].y > 20319 ? 20319 : contacts[i].y);
        rep_local.contacts[out_n].flags = 0x07U; /* Tip=1, InRange=1, Confidence=1 */
        rep_local.contacts[out_n].contact_id = (uint8_t)contacts[i].tracking_id;
        rep_local.contacts[out_n].x = (uint16_t)cx;
        rep_local.contacts[out_n].y = (uint16_t)(20319 - cy);
        out_n++;
    }
    /* Append explicit lift-off (Tip=0, InRange=0, Confidence=1) for any previously active contact now gone */
    for (int p = 0; p < ext->prev_count && out_n < (int)NVT_MAX_REPORT_CONTACTS; p++) {
        uint8_t pid = ext->prev_contacts[p].contact_id;
        BOOLEAN still_down = FALSE;
        for (int i = 0; i < n; i++) {
            if ((uint8_t)contacts[i].tracking_id == pid) { still_down = TRUE; break; }
        }
        if (!still_down) {
            rep_local.contacts[out_n] = ext->prev_contacts[p];
            rep_local.contacts[out_n].flags = 0x04U; /* Tip=0, InRange=0, Confidence=1 = clean lift */
            out_n++;
        }
    }

    /* Do not spam idle empty reports when no finger is down and none just lifted */
    if (out_n == 0) return;
    rep_local.contact_count = (uint8_t)out_n;

    PIRP irp = hid_take_read(&ext->read, FALSE);
    if (!irp)
        return;
    /* Update previous active set ONLY after confirming a HID READ IRP is completing */
    ext->prev_count = n;
    for (int i = 0; i < n; i++) {
        ext->prev_contacts[i] = rep_local.contacts[i];
    }
    ULONG length = IoGetCurrentIrpStackLocation(irp)->Parameters.DeviceIoControl.OutputBufferLength;
    if (irp->UserBuffer && length >= sizeof(NVT_HID_TOUCH_REPORT)) {
        *(NVT_HID_TOUCH_REPORT *)irp->UserBuffer = rep_local;
        irp->IoStatus.Status = STATUS_SUCCESS;
        irp->IoStatus.Information = sizeof(NVT_HID_TOUCH_REPORT);
        IoCompleteRequest(irp, IO_KEYBOARD_INCREMENT);
    } else {
        hid_complete_irp(irp, STATUS_BUFFER_TOO_SMALL, 0);
    }
}

static VOID NvtReleaseAllContacts(NVT_DEV_EXT *ext) {
    if (ext->prev_count <= 0) return;
    NVT_HID_TOUCH_REPORT rep_local;
    for (size_t i = 0; i < sizeof(rep_local); i++) ((uint8_t *)&rep_local)[i] = 0;
    rep_local.report_id = NVT_REPORT_ID_TOUCH;
    rep_local.scan_time = hid_scan_time_100us();
    int out_n = ext->prev_count;
    if (out_n > (int)NVT_MAX_REPORT_CONTACTS) out_n = (int)NVT_MAX_REPORT_CONTACTS;
    for (int p = 0; p < out_n; p++) {
        rep_local.contacts[p] = ext->prev_contacts[p];
        rep_local.contacts[p].flags = 0x04U; /* Tip=0, InRange=0, Confidence=1 = clean lift */
    }
    ext->prev_count = 0;
    rep_local.contact_count = (uint8_t)out_n;
    PIRP irp = hid_take_read(&ext->read, FALSE);
    if (!irp) return;
    ULONG length = IoGetCurrentIrpStackLocation(irp)->Parameters.DeviceIoControl.OutputBufferLength;
    if (irp->UserBuffer && length >= sizeof(NVT_HID_TOUCH_REPORT)) {
        *(NVT_HID_TOUCH_REPORT *)irp->UserBuffer = rep_local;
        irp->IoStatus.Status = STATUS_SUCCESS;
        irp->IoStatus.Information = sizeof(NVT_HID_TOUCH_REPORT);
        IoCompleteRequest(irp, IO_KEYBOARD_INCREMENT);
    } else {
        hid_complete_irp(irp, STATUS_BUFFER_TOO_SMALL, 0);
    }
}

static void nvt_recover_chip(NVT_DEV_EXT *ext, const char *tag) {
    const char *res = "alive";
    uint8_t peek[NVT_THP_PEEK_LEN];
    uint32_t stray_pin = 0xFFFFFFFFU, stray_cfg = 0U, stray_cnt = 0U;
    SM8550_GIC_SPI_INFO gi = { 1U, 0U, 0U, 1U, 0x80U, 0U, 0ULL };
    SM8550_GIC_SPI_INFO gi_pre = gi;
    BOOLEAN healed_gic = FALSE;
    BOOLEAN is_wd = (tag && tag[0] == 'N' && tag[1] == 'v' && tag[2] == 't' && tag[3] == 'W');

    (void)nvt_vote_qup1_and_pins(ext);
    if (ext->tlmm_va) {
        stray_cnt = sm8550_tlmm_mask_stray_irqs(ext->tlmm_va, &stray_pin, &stray_cfg);
        if (stray_cnt > 0U) {
            __atomic_store_n(&ext->last_stray_pin, stray_pin, __ATOMIC_RELAXED);
            __atomic_store_n(&ext->last_stray_cfg, stray_cfg, __ATOMIC_RELAXED);
        }
    }

    BOOLEAN ok = (nvt_peek_frame_header(&ext->chip, peek) == 0 && nvt_peek_valid(peek));
    if (!ok) {
        (void)nvt_reinit_spi_hw(ext);
        if (nvt_start_scanning(&ext->chip, &ext->fw_info) == 0) {
            ws_sleep_ms(15);
            ok = (nvt_peek_frame_header(&ext->chip, peek) == 0 && nvt_peek_valid(peek));
            if (ok) res = "scan_ok";
        }
    }
    if (!ok) {
        /* Panel/D3 power collapse wipes NT36532E RAM firmware: reload firmware cleanly */
        nvt_touch_reset(ext->core);
        if (NT_SUCCESS(nvt_load_firmware(ext))) {
            res = "fw_reload_ok";
        } else {
            res = "fw_reload_fail";
        }
    }
    ext->last_counter = UINT32_MAX;
    ext->consec_err = 0U;
    if (ext->tlmm_va && !__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE)) {
        uint32_t icfg = mmio_read32(ext->tlmm_va, TLMM_GPIO_INTR_CFG(SHENG_GPIO_TOUCH_IRQ));
        if ((icfg & 0xFFU) != 0x77U || !ok) {
            sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, TRUE);
        }
        if (ext->gicd_va && ext->irq_obj &&
            sm8550_gic_spi_info(ext->gicd_va, SM8550_GSIV_TLMM_SUMMARY, &gi)) {
            gi_pre = gi;
            if (ext->saved_gic_prio == 0U && gi.en == 1U && gi.prio > 0U && gi.prio < 0xF0U)
                ext->saved_gic_prio = gi.prio;
            BOOLEAN need_heal = (gi.en == 0U);
            if (!need_heal && gi.en == 1U && gi.pend == 1U && gi.act == 0U) {
                ULONG before_irq = __atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED);
                ws_sleep_ms(25);
                SM8550_GIC_SPI_INFO gi2;
                if (sm8550_gic_spi_info(ext->gicd_va, SM8550_GSIV_TLMM_SUMMARY, &gi2) &&
                    gi2.en == 1U && gi2.pend == 1U && gi2.act == 0U &&
                    __atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED) == before_irq) {
                    gi_pre = gi2;
                    need_heal = TRUE;
                }
            }
            if (need_heal) {
                /* Heal disabled OR wedged-pending GSIV 240 AFTER sweeping stray TLMM pins */
                (void)sm8550_tlmm_mask_stray_irqs(ext->tlmm_va, NULL, NULL);
                sm8550_gpio_intr_clear(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ);
                sm8550_gic_spi_heal_stuck(ext->gicd_va, SM8550_GSIV_TLMM_SUMMARY, ext->saved_gic_prio);
                __atomic_fetch_add(&ext->gic_heal_count, 1U, __ATOMIC_RELAXED);
                (void)sm8550_gic_spi_info(ext->gicd_va, SM8550_GSIV_TLMM_SUMMARY, &gi);
                healed_gic = TRUE;
            }
        }
    }

    /* Avoid spamming NTFS every 4s during healthy idle; always log Resume, reloads, heals, or abnormal GIC state. */
    if (is_wd && !healed_gic && ok && stray_cnt == 0U && gi.en == 1U && gi.pend == 0U) {
        ULONG cnt = ++ext->wd_alive_logs;
        if (cnt > 2U && (cnt % 64U) != 0U)
            return;
    }

    char line[288];
    size_t pos = 0;
    nvt_append_str(line, &pos, sizeof(line), tag);
    nvt_append_str(line, &pos, sizeof(line), ": res=");
    nvt_append_str(line, &pos, sizeof(line), res);
    nvt_append_str(line, &pos, sizeof(line), " irq=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " frm=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->frame_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " err=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->spi_err_count, __ATOMIC_RELAXED));
    nvt_append_str(line, &pos, sizeof(line), " g25=");
    nvt_append_i32(line, &pos, sizeof(line), sm8550_gpio_read(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ) ? 1 : 0);
    nvt_append_str(line, &pos, sizeof(line), " gic240=");
    nvt_append_i32(line, &pos, sizeof(line), (int)gi_pre.en);
    nvt_append_str(line, &pos, sizeof(line), "/");
    nvt_append_i32(line, &pos, sizeof(line), (int)gi_pre.pend);
    nvt_append_str(line, &pos, sizeof(line), "/");
    nvt_append_i32(line, &pos, sizeof(line), (int)gi_pre.act);
    nvt_append_str(line, &pos, sizeof(line), " pr=");
    nvt_append_hex32(line, &pos, sizeof(line), gi_pre.prio);
    nvt_append_str(line, &pos, sizeof(line), " gr=");
    nvt_append_i32(line, &pos, sizeof(line), (int)gi_pre.grp);
    nvt_append_str(line, &pos, sizeof(line), " cf=");
    nvt_append_i32(line, &pos, sizeof(line), (int)gi_pre.cfg);
    nvt_append_str(line, &pos, sizeof(line), " rt=");
    nvt_append_hex32(line, &pos, sizeof(line), (uint32_t)(gi_pre.irouter & 0xFFFFFFFFULL));
    if (healed_gic) {
        nvt_append_str(line, &pos, sizeof(line), "->HEALED(rt=");
        nvt_append_hex32(line, &pos, sizeof(line), (uint32_t)(gi.irouter & 0xFFFFFFFFULL));
        nvt_append_str(line, &pos, sizeof(line), ")");
    }
    nvt_append_str(line, &pos, sizeof(line), " stray=");
    nvt_append_i32(line, &pos, sizeof(line), (int)__atomic_load_n(&ext->stray_isr_count, __ATOMIC_RELAXED));
    uint32_t lpin = __atomic_load_n(&ext->last_stray_pin, __ATOMIC_RELAXED);
    if (lpin < 211U) {
        nvt_append_str(line, &pos, sizeof(line), " pin=");
        nvt_append_i32(line, &pos, sizeof(line), (int)lpin);
    }
    nvt_append_str(line, &pos, sizeof(line), "\r\n");
    line[pos] = 0;
    ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
}

static VOID NvtProcessPending(NVT_DEV_EXT *ext) {
    if (__atomic_exchange_n(&ext->resume_pending, 0, __ATOMIC_ACQ_REL) != 0) {
        if (!__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE))
            nvt_recover_chip(ext, "NvtResume");
    }
    if (__atomic_exchange_n(&ext->wd_pending, 0, __ATOMIC_ACQ_REL) != 0) {
        if (!__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE))
            nvt_recover_chip(ext, "NvtWatchdog");
    }
    if (__atomic_exchange_n(&ext->release_pending, 0, __ATOMIC_ACQ_REL) != 0 ||
        __atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE)) {
        NvtReleaseAllContacts(ext);
        if (__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE))
            return;
    }
    for (unsigned loops = 0; loops < 4U; ++loops) {
        if (__atomic_exchange_n(&ext->work_pending, 0, __ATOMIC_ACQ_REL) == 0 && loops > 0)
            break;
        NvtReadFrame(ext);
        if (__atomic_load_n(&ext->work_pending, __ATOMIC_ACQUIRE) == 0)
            break;
    }
}

static VOID NTAPI NvtInputThread(PVOID Context) {
    NVT_DEV_EXT *ext = (NVT_DEV_EXT *)Context;
    while (__atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) == 0) {
        (void)KeWaitForSingleObject(&ext->input_ev, Executive, KernelMode, FALSE, NULL);
        if (__atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) != 0)
            break;
        while (__atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) == 0 &&
               (__atomic_load_n(&ext->work_pending, __ATOMIC_ACQUIRE) ||
                __atomic_load_n(&ext->release_pending, __ATOMIC_ACQUIRE) ||
                __atomic_load_n(&ext->resume_pending, __ATOMIC_ACQUIRE) ||
                __atomic_load_n(&ext->wd_pending, __ATOMIC_ACQUIRE))) {
            NvtProcessPending(ext);
        }
    }
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static VOID NTAPI NvtWatchdogThread(PVOID Context) {
    NVT_DEV_EXT *ext = (NVT_DEV_EXT *)Context;
    LARGE_INTEGER interval;
    interval.QuadPart = -20000000LL; /* 2-second zero-overhead GIC/TLMM/FW self-heal */
    ULONG last_irq = __atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED);
    ULONG last_frame = __atomic_load_n(&ext->frame_count, __ATOMIC_RELAXED);
    ULONG wd_irq_prev = last_irq;
    ULONG wd_frame_prev = last_frame;
    ULONG storm_ticks = 0U;
    ULONG idle_ticks = 0U;
    while (__atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) == 0) {
        NTSTATUS wt = KeWaitForSingleObject(&ext->stop_ev, Executive, KernelMode, FALSE, &interval);
        if (wt == STATUS_SUCCESS || __atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) != 0)
            break;
        if (__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE) || !ext->tlmm_va || !ext->irq_obj) {
            last_irq = __atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED);
            last_frame = __atomic_load_n(&ext->frame_count, __ATOMIC_RELAXED);
            wd_irq_prev = last_irq;
            wd_frame_prev = last_frame;
            idle_ticks = 0U;
            continue;
        }
        ULONG cur_irq = __atomic_load_n(&ext->irq_count, __ATOMIC_RELAXED);
        ULONG cur_frame = __atomic_load_n(&ext->frame_count, __ATOMIC_RELAXED);
        ULONG irq_delta = cur_irq - wd_irq_prev;
        ULONG frame_delta = cur_frame - wd_frame_prev;
        if (irq_delta > NVT_IRQSTORM_IRQ_THRESHOLD && frame_delta < NVT_IRQSTORM_FRAME_THRESHOLD) {
            if (++storm_ticks >= 2U) {
                char line[160];
                size_t pos = 0;
                nvt_append_str(line, &pos, sizeof(line), "NvtIRQStorm irq_delta=");
                nvt_append_i32(line, &pos, sizeof(line), (int)irq_delta);
                nvt_append_str(line, &pos, sizeof(line), " frame_delta=");
                nvt_append_i32(line, &pos, sizeof(line), (int)frame_delta);
                nvt_append_str(line, &pos, sizeof(line), " -> mask/recover\r\n");
                line[pos] = 0;
                ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
                sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, FALSE);
                __atomic_store_n(&ext->wd_pending, 1, __ATOMIC_RELEASE);
                KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
                storm_ticks = 0U;
            }
        } else {
            storm_ticks = 0U;
        }
        wd_irq_prev = cur_irq;
        wd_frame_prev = cur_frame;
        uint32_t icfg = mmio_read32(ext->tlmm_va, TLMM_GPIO_INTR_CFG(SHENG_GPIO_TOUCH_IRQ));
        BOOLEAN irq_disarmed = ((icfg & 0xFFU) != 0x77U);
        uint32_t gic_en = 1U, gic_pend = 0U, gic_act = 0U;
        if (ext->gicd_va)
            (void)sm8550_gic_spi_state(ext->gicd_va, SM8550_GSIV_TLMM_SUMMARY, &gic_en, &gic_pend, &gic_act);
        BOOLEAN gic_wedged = (gic_en == 0U) || (gic_en == 1U && gic_pend == 1U && gic_act == 0U && cur_irq == last_irq);
        if (cur_irq != last_irq) {
            idle_ticks = 0U;
        } else {
            idle_ticks++;
        }
        if (gic_wedged || irq_disarmed || idle_ticks >= 2U) {
            idle_ticks = 0U;
            __atomic_store_n(&ext->wd_pending, 1, __ATOMIC_RELEASE);
            KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
        }
        if (++ext->wd_stats_ticks >= NVT_STATS_LOG_TICKS) {
            ext->wd_stats_ticks = 0U;
            NvtLogStats(ext);
        }
        last_irq = cur_irq;
        last_frame = cur_frame;
    }
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static VOID NvtIrqDpc(PKDPC Dpc, PVOID DeferredContext, PVOID Arg1, PVOID Arg2) {
    (void)Dpc; (void)Arg1; (void)Arg2;
    PDEVICE_OBJECT dev = (PDEVICE_OBJECT)DeferredContext;
    NVT_DEV_EXT *ext = get_ext(dev);
    if (__atomic_load_n(&ext->stopping, __ATOMIC_ACQUIRE) == 0)
        KeSetEvent(&ext->input_ev, IO_KEYBOARD_INCREMENT, FALSE);
}

static BOOLEAN NvtIsr(PKINTERRUPT Interrupt, PVOID ServiceContext) {
    (void)Interrupt;
    PDEVICE_OBJECT dev = (PDEVICE_OBJECT)ServiceContext;
    NVT_DEV_EXT *ext = get_ext(dev);
    if (!sm8550_gpio_intr_pending(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ)) {
        uint32_t pin = 0xFFFFFFFFU, cfg = 0U, cnt = 0U;
        if (sm8550_tlmm_isr_defend_stray(ext->tlmm_va, &pin, &cfg, &cnt)) {
            if (cnt > 0U) {
                __atomic_fetch_add(&ext->stray_isr_count, cnt, __ATOMIC_RELAXED);
                __atomic_store_n(&ext->last_stray_pin, pin, __ATOMIC_RELAXED);
                __atomic_store_n(&ext->last_stray_cfg, cfg, __ATOMIC_RELAXED);
            }
            return TRUE;
        }
        return FALSE;
    }
    sm8550_gpio_intr_clear(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ);
    __atomic_fetch_add(&ext->irq_count, 1U, __ATOMIC_RELAXED);
    if (__atomic_load_n(&ext->in_d3, __ATOMIC_ACQUIRE)) return TRUE;
    __atomic_store_n(&ext->work_pending, 1, __ATOMIC_RELEASE);
    KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
    return TRUE;
}

static NTSTATUS NvtInternalIoctl(PDEVICE_OBJECT Dev, PIRP Irp) {
    NVT_DEV_EXT *ext = get_ext(Dev);
    PIO_STACK_LOCATION sl = IoGetCurrentIrpStackLocation(Irp);
    ULONG code = sl->Parameters.DeviceIoControl.IoControlCode;
    ULONG out_len = sl->Parameters.DeviceIoControl.OutputBufferLength;
    NTSTATUS st = STATUS_NOT_SUPPORTED;
    ULONG_PTR info = 0;

    if (code == IOCTL_HID_GET_DEVICE_DESCRIPTOR && Irp->UserBuffer && out_len >= sizeof(g_NvtHidDesc)) {
        *(HID_DESCRIPTOR *)Irp->UserBuffer = g_NvtHidDesc;
        st = STATUS_SUCCESS; info = sizeof(g_NvtHidDesc);
    } else if (code == IOCTL_HID_GET_REPORT_DESCRIPTOR && Irp->UserBuffer && out_len >= sizeof(g_NvtHidReportDesc)) {
        uint8_t *dst = (uint8_t *)Irp->UserBuffer;
        for (size_t i = 0; i < sizeof(g_NvtHidReportDesc); i++) dst[i] = g_NvtHidReportDesc[i];
        st = STATUS_SUCCESS; info = sizeof(g_NvtHidReportDesc);
    } else if (code == IOCTL_HID_GET_DEVICE_ATTRIBUTES && Irp->UserBuffer && out_len >= sizeof(HID_DEVICE_ATTRIBUTES)) {
        HID_DEVICE_ATTRIBUTES *a = (HID_DEVICE_ATTRIBUTES *)Irp->UserBuffer;
        a->Size = sizeof(HID_DEVICE_ATTRIBUTES);
        a->VendorID = NVT_VENDOR_ID; a->ProductID = NVT_PRODUCT_ID; a->VersionNumber = 0x0108;
        st = STATUS_SUCCESS; info = sizeof(HID_DEVICE_ATTRIBUTES);
    } else if (code == IOCTL_HID_GET_FEATURE && Irp->UserBuffer) {
        HID_XFER_PACKET *packet = (HID_XFER_PACKET *)Irp->UserBuffer;
        if ((packet->reportId == NVT_REPORT_ID_MAX_CNT || packet->reportId == NVT_REPORT_ID_TOUCH) &&
            packet->reportBuffer && packet->reportBufferLen >= 2U) {
            packet->reportBuffer[0] = packet->reportId;
            packet->reportBuffer[1] = NVT_MAX_REPORT_CONTACTS;
            st = STATUS_SUCCESS; info = 2;
        } else if (packet->reportId == NVT_REPORT_ID_THQA &&
                   packet->reportBuffer && packet->reportBufferLen >= (1U + sizeof(g_NvtThqaBlob))) {
            packet->reportBuffer[0] = NVT_REPORT_ID_THQA;
            for (size_t i = 0; i < sizeof(g_NvtThqaBlob); i++)
                packet->reportBuffer[1U + i] = g_NvtThqaBlob[i];
            st = STATUS_SUCCESS; info = 1U + sizeof(g_NvtThqaBlob);
        }
    } else if (code == IOCTL_HID_READ_REPORT) {
        return hid_queue_read(&ext->read, Irp);
    }

    Irp->IoStatus.Status = st;
    Irp->IoStatus.Information = info;
    IoCompleteRequest(Irp, IO_NO_INCREMENT);
    return st;
}

static NTSTATUS NvtStart(PDEVICE_OBJECT Dev, PDEVICE_OBJECT Pdo, NVT_DEV_EXT *ext) {
    static const uint32_t halts[] = {
        SM8550_GCC_QUP1_CORE2X_CBCR, SM8550_GCC_QUP1_CORE_CBCR,
        SM8550_GCC_QUP1_M_AHB_CBCR, SM8550_GCC_QUP1_S_AHB_CBCR, SM8550_GCC_QUP1_S4_CBCR
    };
    const uint32_t vote = SM8550_GCC_QUP1_CORE_2X_BIT | SM8550_GCC_QUP1_CORE_BIT |
                          SM8550_GCC_QUP1_M_AHB_BIT | SM8550_GCC_QUP1_S_AHB_BIT | SM8550_GCC_QUP1_S4_BIT;
    ext->gcc_va = nvt_map(SM8550_PA_GCC, 0x60000U);
    ext->tlmm_va = nvt_map(SM8550_PA_TLMM, SM8550_SZ_TLMM);
    ext->gicd_va = nvt_map(SM8550_PA_GICD, SM8550_SZ_GICD);
    ext->last_stray_pin = 0xFFFFFFFFU;
    if (!ext->tlmm_va || !geni_vote_clocks(ext->gcc_va, SM8550_GCC_VOTE_1, vote, halts, 5)) {
        ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtStart: FAIL clocks/tlmm\r\n");
        return STATUS_DEVICE_NOT_READY;
    }

    sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, FALSE);
    for (uint32_t pin = SHENG_GPIO_TOUCH_SPI_MISO; pin <= SHENG_GPIO_TOUCH_SPI_CS; ++pin)
        sm8550_gpio_cfg(ext->tlmm_va, pin, 1, 2, TLMM_PULL_NONE, FALSE);
    /* Match mainline sm8550-xiaomi-sheng.dts: GPIO 25 rising-edge push-pull IRQ (bias-disable) */
    sm8550_gpio_cfg(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 0, 0, TLMM_PULL_NONE, FALSE);
    if (!nvt_prepare_spi(ext)) {
        ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtStart: FAIL spi/dma\r\n");
        return STATUS_DEVICE_NOT_READY;
    }

    ext->core        = (struct nvt_touch_core *)ExAllocatePool2(POOL_FLAG_NON_PAGED, sizeof(struct nvt_touch_core), 0x54564E57U);
    ext->scratch_buf = (uint8_t *)ExAllocatePool2(POOL_FLAG_NON_PAGED, NVT_TRANSFER_LEN + 16U, 0x53564E57U);
    ext->rx_buf      = (uint8_t *)ExAllocatePool2(POOL_FLAG_NON_PAGED, NVT_READ_MAX + 16U, 0x52564E57U);
    ext->frame_buf   = (uint8_t *)ExAllocatePool2(POOL_FLAG_NON_PAGED, NVT_THP_FRAME_LEN + 16U, 0x46564E57U);
    ext->matrix_buf  = (int16_t *)ExAllocatePool2(POOL_FLAG_NON_PAGED, NVT_NODES * sizeof(int16_t), 0x4D564E57U);

    if (!ext->core || !ext->scratch_buf || !ext->rx_buf || !ext->frame_buf || !ext->matrix_buf)
        return STATUS_INSUFFICIENT_RESOURCES;
    ext->bus.ctx      = ext;
    ext->bus.xfer     = nvt_win_spi_xfer;
    ext->bus.delay_ms = nvt_win_delay_ms;
    ext->chip = (struct nvt_chip){0};
    ext->chip.bus     = &ext->bus;
    ext->chip.scratch = ext->scratch_buf;
    ext->chip.rxbuf   = ext->rx_buf;
    nvt_touch_reset(ext->core);
    ext->last_counter = UINT32_MAX;

    NTSTATUS status = nvt_load_firmware(ext);
    if (!NT_SUCCESS(status)) {
        ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtStart: FAIL load_firmware\r\n");
        return status;
    }
    ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", "NvtStart v2.3.1.0: OK dedicated-input-thread + floor10 + per-axis-1Euro-rev-reset + WHLK-mm + idle-doze\r\n");

    KeInitializeDpc(&ext->irq_dpc, NvtIrqDpc, Dev);
    KeInitializeEvent(&ext->input_ev, SynchronizationEvent, FALSE);
    __atomic_store_n(&ext->stopping, 0, __ATOMIC_RELEASE);
    {
        HANDLE ith = NULL;
        NTSTATUS ist = PsCreateSystemThread(&ith, 0x001FFFFFUL, NULL, NULL, NULL, NvtInputThread, ext);
        if (!NT_SUCCESS(ist) || !ith)
            return STATUS_INSUFFICIENT_RESOURCES;
        (void)ObReferenceObjectByHandle(ith, 0x001FFFFFUL, NULL, KernelMode, &ext->input_thread, NULL);
        ZwClose(ith);
    }

    IO_CONNECT_INTERRUPT_PARAMETERS connection = {0};
    connection.Version = CONNECT_LINE_BASED;
    connection.LineBased.PhysicalDeviceObject = Pdo;
    connection.LineBased.InterruptObject = &ext->irq_obj;
    connection.LineBased.ServiceRoutine = NvtIsr;
    connection.LineBased.ServiceContext = Dev;
    status = IoConnectInterruptEx(&connection);
    if (NT_SUCCESS(status)) {
        uint32_t stray_pin = 0xFFFFFFFFU, stray_cfg = 0U;
        uint32_t stray_cnt = sm8550_tlmm_mask_stray_irqs(ext->tlmm_va, &stray_pin, &stray_cfg);
        if (stray_cnt > 0U) {
            char line[96];
            size_t pos = 0;
            nvt_append_str(line, &pos, sizeof(line), "TLMM: masked stray=");
            nvt_append_i32(line, &pos, sizeof(line), (int)stray_cnt);
            nvt_append_str(line, &pos, sizeof(line), " first_pin=");
            nvt_append_i32(line, &pos, sizeof(line), (int)stray_pin);
            nvt_append_str(line, &pos, sizeof(line), "\r\n");
            line[pos] = 0;
            ws_log_write(L"\\??\\C:\\Users\\Public\\winsheng_touch.log", line);
        }
        hid_enable_read(&ext->read);
        sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, TRUE);
        if (sm8550_gpio_read(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ)) {
            __atomic_store_n(&ext->work_pending, 1, __ATOMIC_RELEASE);
            KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
        }
        KeInitializeEvent(&ext->stop_ev, NotificationEvent, FALSE);
        HANDLE th = NULL;
        if (NT_SUCCESS(PsCreateSystemThread(&th, 0x001FFFFFUL, NULL, NULL, NULL, NvtWatchdogThread, ext)) && th) {
            (void)ObReferenceObjectByHandle(th, 0x001FFFFFUL, NULL, KernelMode, &ext->wd_thread, NULL);
            ZwClose(th);
        }
    }
    return status;
}

static VOID NvtStop(NVT_DEV_EXT *ext) {
    __atomic_store_n(&ext->stopping, 1, __ATOMIC_RELEASE);
    if (ext->wd_thread) {
        KeSetEvent(&ext->stop_ev, 0, FALSE);
        (void)KeWaitForSingleObject(ext->wd_thread, Executive, KernelMode, FALSE, NULL);
        ObDereferenceObject(ext->wd_thread);
        ext->wd_thread = NULL;
    }
    hid_stop_reads(&ext->read, STATUS_DEVICE_NOT_READY);
    if (ext->irq_obj) {
        sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, FALSE);
        IO_DISCONNECT_INTERRUPT_PARAMETERS connection = { CONNECT_LINE_BASED, { ext->irq_obj } };
        IoDisconnectInterruptEx(&connection);
        ext->irq_obj = NULL;
    }
    KeRemoveQueueDpc(&ext->irq_dpc);
    KeFlushQueuedDpcs();
    if (ext->input_thread) {
        KeSetEvent(&ext->input_ev, 0, FALSE);
        (void)KeWaitForSingleObject(ext->input_thread, Executive, KernelMode, FALSE, NULL);
        ObDereferenceObject(ext->input_thread);
        ext->input_thread = NULL;
    }
    if (ext->core) { ExFreePoolWithTag(ext->core, 0x54564E57U); ext->core = NULL; }
    if (ext->scratch_buf) { ExFreePoolWithTag(ext->scratch_buf, 0x53564E57U); ext->scratch_buf = NULL; }
    if (ext->rx_buf) { ExFreePoolWithTag(ext->rx_buf, 0x52564E57U); ext->rx_buf = NULL; }
    if (ext->frame_buf) { ExFreePoolWithTag(ext->frame_buf, 0x46564E57U); ext->frame_buf = NULL; }
    if (ext->matrix_buf) { ExFreePoolWithTag(ext->matrix_buf, 0x4D564E57U); ext->matrix_buf = NULL; }
    if (ext->dma_buffer) {
        MmFreeContiguousMemorySpecifyCache(ext->dma_buffer, 2U * NVT_DMA_BYTES, MmCached);
        ext->dma_buffer = NULL;
    }
    if (ext->spi_va) { MmUnmapIoSpace((PVOID)ext->spi_va, TB_SE_SIZE); ext->spi_va = NULL; }
    if (ext->wrapper_va) { MmUnmapIoSpace((PVOID)ext->wrapper_va, NVT_WRAPPER_SIZE); ext->wrapper_va = NULL; }
    if (ext->gicd_va) { MmUnmapIoSpace((PVOID)ext->gicd_va, SM8550_SZ_GICD); ext->gicd_va = NULL; }
    if (ext->tlmm_va) { MmUnmapIoSpace((PVOID)ext->tlmm_va, SM8550_SZ_TLMM); ext->tlmm_va = NULL; }
    if (ext->gcc_va) { MmUnmapIoSpace((PVOID)ext->gcc_va, 0x60000U); ext->gcc_va = NULL; }
}

static NTSTATUS NvtPnp(PDEVICE_OBJECT Dev, PIRP Irp) {
    NVT_DEV_EXT *ext = get_ext(Dev);
    HID_DEVICE_EXTENSION *h = (HID_DEVICE_EXTENSION *)Dev->DeviceExtension;
    UCHAR minor = IoGetCurrentIrpStackLocation(Irp)->MinorFunction;

    if (minor == IRP_MN_START_DEVICE) {
        NTSTATUS status = Irp->IoStatus.Status;
        if (IoForwardIrpSynchronously(h->NextDeviceObject, Irp)) {
            status = Irp->IoStatus.Status;
            if (NT_SUCCESS(status))
                status = NvtStart(Dev, h->PhysicalDeviceObject, ext);
        } else {
            status = STATUS_INSUFFICIENT_RESOURCES;
        }
        if (!NT_SUCCESS(status))
            NvtStop(ext);
        hid_complete_irp(Irp, status, 0);
        return status;
    }
    if (minor == IRP_MN_STOP_DEVICE || minor == IRP_MN_SURPRISE_REMOVAL || minor == IRP_MN_REMOVE_DEVICE)
        NvtStop(ext);

    IoSkipCurrentIrpStackLocation(Irp);
    return IoCallDriver(h->NextDeviceObject, Irp);
}

static NTSTATUS NvtAddDevice(PDRIVER_OBJECT DriverObject, PDEVICE_OBJECT FunctionalDeviceObject) {
    (void)DriverObject;
    NVT_DEV_EXT *ext = get_ext(FunctionalDeviceObject);
    for (size_t i = 0; i < sizeof(*ext); i++) ((uint8_t *)ext)[i] = 0;
    FunctionalDeviceObject->Flags &= ~DO_DEVICE_INITIALIZING;
    return STATUS_SUCCESS;
}

static NTSTATUS NvtPower(PDEVICE_OBJECT Dev, PIRP Irp) {
    HID_DEVICE_EXTENSION *h = (HID_DEVICE_EXTENSION *)Dev->DeviceExtension;
    NVT_DEV_EXT *ext = get_ext(Dev);
    PIO_STACK_LOCATION sl = IoGetCurrentIrpStackLocation(Irp);
    if (sl->MinorFunction == IRP_MN_SET_POWER && sl->Parameters.Power.Type == DevicePowerState) {
        if (sl->Parameters.Power.State != PowerDeviceD0) {
            __atomic_store_n(&ext->in_d3, 1, __ATOMIC_RELEASE);
            __atomic_store_n(&ext->release_pending, 1, __ATOMIC_RELEASE);
            if (ext->tlmm_va) sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, FALSE);
            if (ext->irq_obj) KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
        } else {
            __atomic_store_n(&ext->in_d3, 0, __ATOMIC_RELEASE);
            ext->last_counter = UINT32_MAX;
            ext->consec_err = 0U;
            if (ext->tlmm_va && ext->irq_obj) {
                (void)sm8550_tlmm_mask_stray_irqs(ext->tlmm_va, NULL, NULL);
                sm8550_gpio_intr_arm(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ, 1, TRUE);
                __atomic_store_n(&ext->resume_pending, 1, __ATOMIC_RELEASE);
                if (sm8550_gpio_read(ext->tlmm_va, SHENG_GPIO_TOUCH_IRQ))
                    __atomic_store_n(&ext->work_pending, 1, __ATOMIC_RELEASE);
                KeInsertQueueDpc(&ext->irq_dpc, NULL, NULL);
            }
        }
    }
    PoStartNextPowerIrp(Irp);
    IoSkipCurrentIrpStackLocation(Irp);
    return PoCallDriver(h->NextDeviceObject, Irp);
}

static NTSTATUS NvtPassThrough(PDEVICE_OBJECT Dev, PIRP Irp) {
    HID_DEVICE_EXTENSION *h = (HID_DEVICE_EXTENSION *)Dev->DeviceExtension;
    IoSkipCurrentIrpStackLocation(Irp);
    return IoCallDriver(h->NextDeviceObject, Irp);
}

static VOID NvtUnload(PDRIVER_OBJECT DriverObject) { (void)DriverObject; }

NTSTATUS DriverEntry(PDRIVER_OBJECT DriverObject, PUNICODE_STRING RegistryPath) {
    DriverObject->DriverUnload = NvtUnload;
    DriverObject->DriverExtension->AddDevice = NvtAddDevice;
    for (int i = 0; i <= IRP_MJ_MAXIMUM_FUNCTION; i++) DriverObject->MajorFunction[i] = NvtPassThrough;
    DriverObject->MajorFunction[IRP_MJ_INTERNAL_DEVICE_CONTROL] = NvtInternalIoctl;
    DriverObject->MajorFunction[IRP_MJ_POWER] = NvtPower;
    DriverObject->MajorFunction[IRP_MJ_PNP] = NvtPnp;

    HID_MINIDRIVER_REGISTRATION reg = { 1, DriverObject, RegistryPath, sizeof(NVT_DEV_EXT), FALSE, {0} };
    return HidRegisterMinidriver(&reg);
}
