use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::mem::{align_of, offset_of, size_of};
use core::ptr::{addr_of, addr_of_mut, copy_nonoverlapping, null_mut};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU64, Ordering};

use rupti::counter_ops::{FullSnapshot, Snapshot, TERMINAL_GAP};
use rupti::cupti_ops::{
    fnv1a_bytes, profiler_backend_status, profiler_configure_check, profiler_data_size,
    profiler_deadline_catchup, profiler_decode_stop_reason, profiler_dma_limit,
    profiler_image_capacity, profiler_image_header_valid_for, profiler_image_layout,
    profiler_pm_status, profiler_sample_deltas, profiler_sample_offset, profiler_sample_offset_in,
    profiler_stop_snapshot, profiler_type_valid, profiler_valid_plan, DMA_DRAIN_BATCH,
    IMAGE_SIGNATURE_V2, PLAN_SIGNATURE, PM_ALL_METRICS, PM_BASIC_METRICS, PM_COUNTER_SLOTS,
    PM_HEADER_SIZE, PM_HEADER_SIZE_V1, PM_MAX_GPUS, PM_MAX_HOSTS, PM_SAMPLE_SIZE,
};
use rupti::pma::{
    chip_supported_mask, dram_window_representable, eval_formula, formula, formula_bit,
    formula_slots, lts_window_representable, periodic_mask_feasible, sysclk_cycles_to_ns,
    SampleRing,
};

use crate::common::{self, SavedErrno};
use crate::{ffi, fn_from_ptr};

const SESSION_UNBOUNDED: u32 = 1 << 31;
const SESSION_ID_MASK: u32 = !SESSION_UNBOUNDED;
const PM_LTS_SLOT_MASK: u32 = 1 << 2;
const PM_PEAK_SLOT_MASK: u32 = PM_LTS_SLOT_MASK | (1 << 3) | (1 << 9) | (1 << 10);
const DMA_DRAIN_ROUNDS: usize = 16;
const SAMPLE_WORDS: usize = PM_SAMPLE_SIZE / 8;
const MAX_METRIC_NAME_LEN: usize = 128;
const MAX_EVAL_METRICS: usize = 64;
const CLOCK_MONOTONIC: c_int = 1;
const CLOCK_MONOTONIC_RAW: c_int = 4;
const TIMER_ABSTIME: c_int = 1;
const EINTR: c_int = 4;
const EACCES: c_int = 13;
const EBUSY: c_int = 16;
const ENODEV: c_int = 19;

// Thin pointers give callers a contiguous C array. All entries point to
// immutable, NUL-terminated literals with process lifetime.
#[repr(transparent)]
struct Name(*const c_char);
unsafe impl Sync for Name {}

macro_rules! names {
    ($($name:literal),+ $(,)?) => { &[$(Name($name.as_ptr())),+] };
}

static SUPPORTED_CHIPS: &[Name] = names![
    c"GA100", c"AD102", c"AD103", c"GH100", c"GB100", c"GB110", c"GB203", c"GB202", c"GB20B",
    c"GB10",
];

struct Metric {
    base: &'static CStr,
    description: &'static CStr,
    unit: &'static CStr,
    dimension: &'static CStr,
    suffixes: &'static [Name],
    variants: &'static [(&'static CStr, u32)],
}

struct MetricGroup {
    names: &'static [Name],
    metrics: &'static [Metric],
}

// Keep enumeration and evaluation in sync, including the legacy aliases.
macro_rules! metric_group {
    ($($base:literal, $description:literal, $unit:literal, $dim:literal,
        [$($suffix:literal => $id:literal),+];)+) => {
        MetricGroup {
            names: names![$($base),+],
            metrics: &[$(Metric {
                base: $base, description: $description, unit: $unit, dimension: $dim,
                suffixes: names![$($suffix),+],
                variants: &[$(($suffix, $id)),+],
            }),+],
        }
    };
}

static METRICS: [MetricGroup; 3] = [
    // Counters
    metric_group! {
        c"sm__cycles_active", c"Active SM cycles", c"sm", c"cycle",
            [c".sum" => 0, c".sum.per_second" => 38, c".avg.pct_of_peak_sustained_elapsed" => 21];
        c"sm__cycles_elapsed", c"Elapsed cycles", c"sm", c"cycle",
            [c".sum" => 1, c".avg.per_second" => 23, c".sum.per_second" => 46];
        c"sm__inst_issued", c"Instructions issued", c"sm", c"instruction",
            [c".sum" => 2, c".sum.per_second" => 39];
        c"sm__warps_active", c"Active warps", c"sm", c"warp",
            [c".avg.pct_of_peak_sustained_active" => 3, c".sum" => 37,
             c".avg.pct_of_peak_sustained_elapsed" => 44, c".sum.per_second" => 45];
        c"sm__pipe_tensor_cycles_active", c"Active tensor pipeline cycles", c"sm", c"cycle",
            [c".sum" => 4, c".sum.per_second" => 43,
             c".avg.pct_of_peak_sustained_elapsed" => 5];
        c"l1tex__t_sectors", c"L1 texture cache sectors", c"l1tex", c"sector",
            [c".sum" => 6, c".sum.per_second" => 40];
        c"l1tex__t_bytes", c"L1 texture cache bytes", c"l1tex", c"byte",
            [c".sum" => 52, c".sum.per_second" => 57];
        c"lts__t_sectors", c"L2 cache sectors", c"lts", c"sector",
            [c".sum" => 7, c".avg.pct_of_peak_sustained_elapsed" => 31, c".sum.per_second" => 41];
        c"lts__t_bytes", c"L2 cache bytes", c"lts", c"byte",
            [c".sum" => 51, c".sum.per_second" => 56];
        c"gpu__time_duration", c"Time between sample timestamps", c"gpu", c"nsecond",
            [c".sum" => 35, c".avg" => 35];
        c"pcie__bytes", c"PCIe bytes read and written", c"pcie", c"byte",
            [c".sum" => 36, c".sum.per_second" => 47];
        c"dram__sectors", c"DRAM sectors transferred", c"dram", c"sector",
            [c".sum" => 48, c".sum.per_second" => 53];
        c"dram__sectors_read", c"DRAM sectors read", c"dram", c"sector",
            [c".sum" => 49, c".sum.per_second" => 54];
        c"dram__sectors_write", c"DRAM sectors written", c"dram", c"sector",
            [c".sum" => 50, c".sum.per_second" => 55];
        c"dram__bytes", c"DRAM bytes transferred", c"dram", c"byte",
            [c".sum" => 9, c".sum.per_second" => 24];
        c"dram__bytes_read", c"DRAM bytes read", c"dram", c"byte",
            [c".sum" => 10, c".sum.per_second" => 25];
        c"dram__bytes_write", c"DRAM bytes written", c"dram", c"byte",
            [c".sum" => 11, c".sum.per_second" => 26];
        c"nvlrx__bytes", c"NVLink bytes received", c"nvlrx", c"byte",
            [c".sum" => 12, c".sum.per_second" => 27];
        c"nvltx__bytes", c"NVLink bytes transmitted", c"nvltx", c"byte",
            [c".sum" => 13, c".sum.per_second" => 28];
        c"pcie__read_bytes", c"PCIe bytes read", c"pcie", c"byte",
            [c".sum" => 14, c".sum.per_second" => 29];
        c"pcie__write_bytes", c"PCIe bytes written", c"pcie", c"byte",
            [c".sum" => 15, c".sum.per_second" => 30];
        c"sm__pipe_tensor_cycles_active_realtime", c"Active tensor pipeline cycles", c"sm", c"cycle",
            [c".sum" => 4, c".sum.per_second" => 43,
             c".avg.pct_of_peak_sustained_elapsed" => 5];
        c"dramc__sectors", c"DRAM sectors transferred", c"dram", c"sector",
            [c".sum" => 48, c".sum.per_second" => 53];
        c"dramc__sectors_read", c"DRAM sectors read", c"dram", c"sector",
            [c".sum" => 49, c".sum.per_second" => 54];
        c"dramc__sectors_write", c"DRAM sectors written", c"dram", c"sector",
            [c".sum" => 50, c".sum.per_second" => 55];
        c"dramc__bytes", c"DRAM bytes transferred", c"dram", c"byte",
            [c".sum" => 9, c".sum.per_second" => 24];
        c"dramc__bytes_read", c"DRAM bytes read", c"dram", c"byte",
            [c".sum" => 10, c".sum.per_second" => 25];
        c"dramc__bytes_write", c"DRAM bytes written", c"dram", c"byte",
            [c".sum" => 11, c".sum.per_second" => 26];
        c"gpc__cycles_elapsed", c"Elapsed GPC cycles per second", c"gpc", c"cycle/second",
            [c".avg.per_second" => 23];
        c"PCI.TriageCompute.pcie__read_bytes", c"PCIe bytes read", c"pcie", c"byte",
            [c".sum" => 14, c".sum.per_second" => 29];
        c"PCI.TriageCompute.pcie__write_bytes", c"PCIe bytes written", c"pcie", c"byte",
            [c".sum" => 15, c".sum.per_second" => 30];
    },
    // Ratios
    metric_group! {
        c"lts__t_sector_hit_rate", c"L2 sector hit rate", c"lts", c"percent",
            [c".pct" => 8];
        c"smsp__warp_issue_stalled_long_scoreboard_per_warp_active", c"Warps stalled on a long scoreboard dependency", c"smsp", c"percent",
            [c".pct" => 16];
        c"smsp__warp_issue_stalled_wait_per_warp_active", c"Warps stalled on a fixed latency dependency", c"smsp", c"percent",
            [c".pct" => 17];
        c"smsp__warp_issue_stalled_barrier_per_warp_active", c"Warps stalled at a barrier", c"smsp", c"percent",
            [c".pct" => 18];
        c"smsp__warp_issue_stalled_short_scoreboard_per_warp_active", c"Warps stalled on a short scoreboard dependency", c"smsp", c"percent",
            [c".pct" => 19];
        c"smsp__warp_issue_stalled_math_pipe_throttle_per_warp_active", c"Warps stalled on a busy math pipeline", c"smsp", c"percent",
            [c".pct" => 20];
    },
    // Throughput
    metric_group! {
        c"sm__issue_active", c"SM issue throughput relative to peak", c"sm", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 22];
        c"lts__throughput", c"L2 throughput relative to peak", c"lts", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 31];
        c"lts__t_sector_throughput", c"L2 sector throughput relative to peak", c"lts", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 31];
        c"dram__throughput", c"DRAM throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 32];
        c"dramc__throughput", c"DRAM throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 32];
        c"dram__read_throughput", c"DRAM read throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 33];
        c"dramc__read_throughput", c"DRAM read throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 33];
        c"dram__write_throughput", c"DRAM write throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 34];
        c"dramc__write_throughput", c"DRAM write throughput relative to peak", c"dram", c"percent",
            [c".avg.pct_of_peak_sustained_elapsed" => 34];
    },
];

#[repr(C)]
struct ParamHeader {
    struct_size: usize,
    p_priv: *mut c_void,
}
#[repr(C)]
struct ObjParam {
    struct_size: usize,
    p_priv: *mut c_void,
    object: *mut c_void,
}
#[repr(C)]
struct PmSamplingEnable {
    struct_size: usize,
    p_priv: *mut c_void,
    device_index: usize,
    p_pm_sampling_object: *mut c_void,
}
#[repr(C)]
struct PmSamplingSetConfig {
    struct_size: usize,
    p_priv: *mut c_void,
    p_pm_sampling_object: *mut c_void,
    config_size: usize,
    p_config: *const u8,
    hardware_buffer_size: usize,
    sampling_interval: u64,
    trigger_mode: u32,
    hw_buffer_append_mode: u32,
}
#[repr(C)]
struct PmSamplingDecodeData {
    struct_size: usize,
    p_priv: *mut c_void,
    p_pm_sampling_object: *mut c_void,
    p_counter_data_image: *mut u8,
    counter_data_image_size: usize,
    decode_stop_reason: u32,
    overflow: u8,
}
#[repr(C)]
struct PmSamplingGetCounterAvailability {
    struct_size: usize,
    p_priv: *mut c_void,
    device_index: usize,
    counter_availability_image_size: usize,
    p_counter_availability_image: *mut u8,
}
#[repr(C)]
struct PmSamplingGetCounterDataSize {
    struct_size: usize,
    p_priv: *mut c_void,
    p_pm_sampling_object: *mut c_void,
    p_metric_names: *const *const c_char,
    num_metrics: usize,
    max_samples: u32,
    counter_data_size: usize,
}
#[repr(C)]
struct PmSamplingGetCounterDataInfo {
    struct_size: usize,
    p_priv: *mut c_void,
    p_counter_data_image: *const u8,
    counter_data_image_size: usize,
    num_total_samples: usize,
    num_populated_samples: usize,
    num_completed_samples: usize,
}
#[repr(C)]
struct PmSamplingCounterDataImageInitialize {
    struct_size: usize,
    p_priv: *mut c_void,
    p_pm_sampling_object: *mut c_void,
    counter_data_size: usize,
    p_counter_data: *mut u8,
}
#[repr(C)]
struct PmSamplingCounterDataGetSampleInfo {
    struct_size: usize,
    p_priv: *mut c_void,
    p_pm_sampling_object: *mut c_void,
    p_counter_data_image: *const u8,
    counter_data_image_size: usize,
    sample_index: usize,
    start_timestamp: u64,
    end_timestamp: u64,
}
#[repr(C)]
struct ProfilerHostGetSupportedChips {
    struct_size: usize,
    p_priv: *mut c_void,
    num_chips: usize,
    pp_chip_names: *const *const c_char,
}
#[repr(C)]
struct ProfilerHostGetBaseMetrics {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    metric_type: u32,
    pp_metric_names: *const *const c_char,
    num_metrics: usize,
}
#[repr(C)]
struct ProfilerHostGetSubMetrics {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    metric_type: u32,
    p_metric_name: *const c_char,
    num_of_submetrics: usize,
    pp_sub_metrics: *const *const c_char,
}
#[repr(C)]
struct ProfilerHostGetMetricProperties {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    p_metric_name: *const c_char,
    p_description: *const c_char,
    p_hw_unit: *const c_char,
    p_dim_unit: *const c_char,
    metric_type: u32,
}
#[repr(C)]
struct ProfilerHostGetMaxNumHardwareMetricsPerPass {
    struct_size: usize,
    p_priv: *mut c_void,
    profiler_type: u32,
    p_chip_name: *const c_char,
    p_counter_availability_image: *mut u8,
    max_metrics_per_pass: usize,
}
#[repr(C)]
struct ProfilerHostGetRangeName {
    struct_size: usize,
    p_priv: *mut c_void,
    p_counter_data_image: *const u8,
    counter_data_image_size: usize,
    range_index: usize,
    delimiter: *const c_char,
    p_range_name: *const c_char,
}
const _: () = {
    assert!(size_of::<ProfilerHostGetSupportedChips>() == 32);
    assert!(offset_of!(ProfilerHostGetSupportedChips, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetSupportedChips, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetSupportedChips, num_chips) == 16);
    assert!(offset_of!(ProfilerHostGetSupportedChips, pp_chip_names) == 24);
    assert!(size_of::<ProfilerHostGetBaseMetrics>() == 48);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, p_host_object) == 16);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, metric_type) == 24);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, pp_metric_names) == 32);
    assert!(offset_of!(ProfilerHostGetBaseMetrics, num_metrics) == 40);
    assert!(size_of::<ProfilerHostGetSubMetrics>() == 56);
    assert!(offset_of!(ProfilerHostGetSubMetrics, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetSubMetrics, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetSubMetrics, p_host_object) == 16);
    assert!(offset_of!(ProfilerHostGetSubMetrics, metric_type) == 24);
    assert!(offset_of!(ProfilerHostGetSubMetrics, p_metric_name) == 32);
    assert!(offset_of!(ProfilerHostGetSubMetrics, num_of_submetrics) == 40);
    assert!(offset_of!(ProfilerHostGetSubMetrics, pp_sub_metrics) == 48);
    assert!(size_of::<ProfilerHostGetMetricProperties>() == 64);
    assert!(offset_of!(ProfilerHostGetMetricProperties, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_host_object) == 16);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_metric_name) == 24);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_description) == 32);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_hw_unit) == 40);
    assert!(offset_of!(ProfilerHostGetMetricProperties, p_dim_unit) == 48);
    assert!(offset_of!(ProfilerHostGetMetricProperties, metric_type) == 56);
    assert!(size_of::<ProfilerHostGetMaxNumHardwareMetricsPerPass>() == 48);
    assert!(offset_of!(ProfilerHostGetMaxNumHardwareMetricsPerPass, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetMaxNumHardwareMetricsPerPass, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetMaxNumHardwareMetricsPerPass, profiler_type) == 16);
    assert!(offset_of!(ProfilerHostGetMaxNumHardwareMetricsPerPass, p_chip_name) == 24);
    assert!(
        offset_of!(
            ProfilerHostGetMaxNumHardwareMetricsPerPass,
            p_counter_availability_image
        ) == 32
    );
    assert!(
        offset_of!(
            ProfilerHostGetMaxNumHardwareMetricsPerPass,
            max_metrics_per_pass
        ) == 40
    );
    assert!(size_of::<ProfilerHostGetRangeName>() == 56);
    assert!(offset_of!(ProfilerHostGetRangeName, struct_size) == 0);
    assert!(offset_of!(ProfilerHostGetRangeName, p_priv) == 8);
    assert!(offset_of!(ProfilerHostGetRangeName, p_counter_data_image) == 16);
    assert!(offset_of!(ProfilerHostGetRangeName, counter_data_image_size) == 24);
    assert!(offset_of!(ProfilerHostGetRangeName, range_index) == 32);
    assert!(offset_of!(ProfilerHostGetRangeName, delimiter) == 40);
    assert!(offset_of!(ProfilerHostGetRangeName, p_range_name) == 48);
};
#[repr(C)]
struct ProfilerHostInitialize {
    struct_size: usize,
    p_priv: *mut c_void,
    profiler_type: u32,
    p_chip_name: *const c_char,
    p_counter_availability_image: *const u8,
    p_host_object: *mut c_void,
}
#[repr(C)]
struct ProfilerHostConfigAddMetrics {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    pp_metric_names: *const *const c_char,
    num_metrics: usize,
}
#[repr(C)]
struct ProfilerHostGetConfigImageSize {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    config_image_size: usize,
}
#[repr(C)]
struct ProfilerHostGetConfigImage {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    config_image_size: usize,
    p_config_image: *mut u8,
}
#[repr(C)]
struct ProfilerHostGetNumOfPasses {
    struct_size: usize,
    p_priv: *mut c_void,
    config_image_size: usize,
    p_config_image: *mut u8,
    num_of_passes: usize,
}
#[repr(C)]
struct ProfilerHostEvaluateToGpuValues {
    struct_size: usize,
    p_priv: *mut c_void,
    p_host_object: *mut c_void,
    p_counter_data_image: *const u8,
    counter_data_image_size: usize,
    range_index: usize,
    pp_metric_names: *const *const c_char,
    num_metrics: usize,
    p_metric_values: *mut f64,
}
// Keep the selected formulas on the host. Only raw dependencies cross
// the configuration ABI so existing providers can consume new formulas.
struct MetricPlan {
    mask: u64,
}

impl MetricPlan {
    fn dependencies(&self) -> u32 {
        let mut slots = 0;
        for id in 0..64 {
            if self.mask & (1u64 << id) != 0 {
                if let Some(f) = formula(id) {
                    slots |= formula_slots(f);
                }
            }
        }
        slots
    }

    fn wire(&self) -> WirePlan {
        let slots = self.dependencies();
        // Timestamp-only sampling still needs a physical trigger source.
        WirePlan {
            signature: PLAN_SIGNATURE,
            mask: if slots == 0 && self.mask != 0 {
                1 << 4
            } else {
                slots
            },
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct WirePlan {
    signature: u32,
    mask: u32,
}
impl WirePlan {
    fn feasible(self, available: u32) -> bool {
        self.signature == PLAN_SIGNATURE && periodic_mask_feasible(self.mask, available)
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CounterSample {
    start: u64,
    end: u64,
    delta: [u32; 20],
    peak_warps: u32,
    reserved: u32,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct ImageHeaderV1 {
    plan: WirePlan,
    count: usize,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct ImageHeader {
    plan: WirePlan,
    count: u32,
    session: u32,
    peak_dram_bps: u64,
    peak_lts_sps: u64,
}
#[repr(C)]
struct SampleCell {
    sequence: AtomicU64,
    words: [AtomicU64; SAMPLE_WORDS],
}

const _: () = {
    assert!(size_of::<ImageHeaderV1>() == PM_HEADER_SIZE_V1);
    assert!(size_of::<WirePlan>() == 8 && size_of::<ImageHeader>() == PM_HEADER_SIZE);
    assert!(size_of::<CounterSample>() == PM_SAMPLE_SIZE && PM_SAMPLE_SIZE == SAMPLE_WORDS * 8);
    assert!(size_of::<SampleCell>() == (SAMPLE_WORDS + 1) * 8);
    assert!(size_of::<ParamHeader>() == 16 && size_of::<ObjParam>() == 24);
    assert!(offset_of!(ObjParam, object) == 16 && offset_of!(PmSamplingEnable, device_index) == 16);
    assert!(size_of::<PmSamplingEnable>() == 32);
    assert!(
        size_of::<PmSamplingSetConfig>() == 64
            && offset_of!(PmSamplingSetConfig, trigger_mode) == 56
    );
    assert!(
        size_of::<PmSamplingDecodeData>() == 48 && offset_of!(PmSamplingDecodeData, overflow) == 44
    );
    assert!(
        size_of::<PmSamplingGetCounterAvailability>() == 40
            && offset_of!(PmSamplingGetCounterAvailability, device_index) == 16
    );
    assert!(
        size_of::<PmSamplingGetCounterDataSize>() == 56
            && offset_of!(PmSamplingGetCounterDataSize, counter_data_size) == 48
    );
    assert!(size_of::<PmSamplingGetCounterDataInfo>() == 56);
    assert!(size_of::<PmSamplingCounterDataImageInitialize>() == 40);
    assert!(size_of::<PmSamplingCounterDataGetSampleInfo>() == 64);
    assert!(
        size_of::<ProfilerHostInitialize>() == 48
            && offset_of!(ProfilerHostInitialize, p_chip_name) == 24
    );
    assert!(
        size_of::<ProfilerHostConfigAddMetrics>() == 40
            && size_of::<ProfilerHostGetConfigImageSize>() == 32
    );
    assert!(
        size_of::<ProfilerHostGetConfigImage>() == 40
            && size_of::<ProfilerHostGetNumOfPasses>() == 40
    );
    assert!(size_of::<ProfilerHostEvaluateToGpuValues>() == 72);
};

type ClockFn = unsafe extern "C" fn() -> u64;
type FullSnapFn = unsafe extern "C" fn(u32, ClockFn, *mut FullSnapshot) -> c_int;
type BasicSnapFn = unsafe extern "C" fn(u32, ClockFn, *mut Snapshot) -> c_int;
type UnitDevFn = unsafe extern "C" fn(u32) -> c_int;
type PeaksFn = unsafe extern "C" fn(u32, *mut [u64; 3]) -> c_int;
type DevArgFn = unsafe extern "C" fn(u32, u64) -> c_int;
type StreamStartGenFn = unsafe extern "C" fn(u32, u64, u64, u32) -> c_int;
type StreamDrainGenFn = unsafe extern "C" fn(
    u32,
    u64,
    *mut FullSnapshot,
    usize,
    *mut usize,
    *mut c_int,
    *mut u64,
) -> c_int;
type StreamDrainFn =
    unsafe extern "C" fn(u32, *mut FullSnapshot, usize, *mut usize, *mut c_int) -> c_int;

#[derive(Clone, Copy)]
struct Reader {
    full: Option<FullSnapFn>,
    basic: Option<BasicSnapFn>,
    close: Option<UnitDevFn>,
    stream_start: Option<DevArgFn>,
    stream_stop: Option<UnitDevFn>,
    stream_drain: Option<StreamDrainFn>,
    auto_open_peaks: Option<PeaksFn>,
    close_gen: Option<DevArgFn>,
    stream_start_gen: Option<StreamStartGenFn>,
    stream_stop_gen: Option<DevArgFn>,
    stream_drain_gen: Option<StreamDrainGenFn>,
}

impl Reader {
    fn owns_collector(&self) -> bool {
        self.close.is_some() || self.close_gen.is_some()
    }

    const fn empty() -> Self {
        Self {
            full: None,
            basic: None,
            close: None,
            stream_start: None,
            stream_stop: None,
            stream_drain: None,
            auto_open_peaks: None,
            close_gen: None,
            stream_start_gen: None,
            stream_stop_gen: None,
            stream_drain_gen: None,
        }
    }
}

/// Read-only while `sample_worker` runs; mutated only under `busy` when `!running`.
struct RunConfig {
    device: u32,
    interval: u64,
    capacity: u64,
    reader: Reader,
    ring: *mut SampleCell,
}

/// Control-plane state exclusively accessed under `busy` (never touched by `sample_worker`).
struct CtrlState {
    plan: MetricPlan,
    config: WirePlan,
    running: bool,
    stopped: bool,
    dma_stream: bool,
    dma_primed: bool,
    dma_overflow: bool,
    dma_more: bool,
    dma_terminal: bool,
    dma_ov_empty: bool,
    peak_gen: u64,
    peak_pending: bool, // A batch or stopped tail still needs confirmation.
    peaks_ok: bool,
    pending_close: bool, // Close is owed until success or confirmed loss.
    available: u32,
    consumed: u64,
    session: u32,
    peak_dram_bps: u64,
    peak_lts_sps: u64,
    worker: usize,
    worker_pin: *mut c_void,
    dma_batch: *mut FullSnapshot,
}

impl CtrlState {
    const fn new() -> Self {
        let zero_plan = WirePlan {
            signature: 0,
            mask: 0,
        };
        Self {
            plan: MetricPlan { mask: 0 },
            config: zero_plan,
            running: false,
            stopped: false,
            dma_stream: false,
            dma_primed: false,
            dma_overflow: false,
            dma_more: false,
            dma_terminal: false,
            dma_ov_empty: false,
            peak_gen: 0,
            peak_pending: false,
            peaks_ok: false,
            pending_close: false,
            available: 0,
            consumed: 0,
            session: 0,
            peak_dram_bps: 0,
            peak_lts_sps: 0,
            worker: 0,
            worker_pin: null_mut(),
            dma_batch: null_mut(),
        }
    }
}

struct ProfilerSlot {
    busy: AtomicBool,
    object: AtomicPtr<c_void>,
    quit: AtomicBool,
    reprime: AtomicBool,
    error: AtomicI32,
    published: AtomicU64,
    cfg: UnsafeCell<RunConfig>,
    previous: UnsafeCell<FullSnapshot>,
    ctrl: UnsafeCell<CtrlState>,
}

unsafe impl Sync for ProfilerSlot {}

impl ProfilerSlot {
    const fn new() -> Self {
        Self {
            busy: AtomicBool::new(false),
            object: AtomicPtr::new(null_mut()),
            quit: AtomicBool::new(false),
            reprime: AtomicBool::new(false),
            error: AtomicI32::new(0),
            published: AtomicU64::new(0),
            cfg: UnsafeCell::new(RunConfig {
                device: 0,
                interval: 0,
                capacity: 0,
                reader: Reader::empty(),
                ring: null_mut(),
            }),
            previous: UnsafeCell::new(FullSnapshot {
                time: 0,
                words: [0; 20],
                peak_warps: 0,
                reserved: 0,
            }),
            ctrl: UnsafeCell::new(CtrlState::new()),
        }
    }
}

static PROFILERS: [ProfilerSlot; PM_MAX_GPUS] = [const { ProfilerSlot::new() }; PM_MAX_GPUS];
static HOSTS: [ProfilerSlot; PM_MAX_HOSTS] = [const { ProfilerSlot::new() }; PM_MAX_HOSTS];
static PROFILER_INITIALIZED: AtomicBool = AtomicBool::new(false);

static SYM_SUPPORTED: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PEAKS: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_AUTO_OPEN_PEAKS: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CLOSE_GEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_START_GEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_STOP_GEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_DRAIN_STATUS_GEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_DRAIN_GEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_FULL: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_BASIC: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_AUTO_OPEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_AUTO_CLOSE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_START: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_STOP: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_DRAIN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

unsafe fn read_cstr_bounded(
    ptr: *const c_char,
    buf: &mut [u8; MAX_METRIC_NAME_LEN],
) -> Option<usize> {
    let mut len = 0usize;
    while len < MAX_METRIC_NAME_LEN {
        if !common::valid::<u8>(ptr.cast(), len + 1) {
            return None;
        }
        let b = unsafe { *ptr.cast::<u8>().add(len) };
        if b == 0 {
            return Some(len);
        }
        if let Some(dst) = buf.get_mut(len) {
            *dst = b;
        }
        len += 1;
    }
    None
}

fn lookup_metric(name: &[u8], allow_base: bool) -> Option<(u32, &'static Metric, Option<u32>)> {
    for (kind, group) in METRICS.iter().enumerate() {
        for metric in group.metrics {
            let Some(tail) = name.strip_prefix(metric.base.to_bytes()) else {
                continue;
            };
            if allow_base && tail.is_empty() {
                return Some((kind as u32, metric, None));
            }
            for &(suffix, id) in metric.variants {
                if tail == suffix.to_bytes() {
                    return Some((kind as u32, metric, Some(id)));
                }
            }
        }
    }
    None
}

fn find_metric(name: &[u8]) -> Option<u32> {
    lookup_metric(name, false)?.2
}

unsafe fn select_metrics(
    names: *const *const c_char,
    count: usize,
    mask: &mut u64,
    sample: Option<(&CounterSample, &ImageHeader)>,
    values: *mut f64,
) -> c_int {
    if count == 0 || count > MAX_EVAL_METRICS || !common::valid::<*const c_char>(names, count) {
        return 1;
    }
    if sample.is_some() && !common::valid::<f64>(values, count) {
        return 1;
    }
    let (mut selected, mut result, mut i) = (0u64, [0.0f64; MAX_EVAL_METRICS], 0usize);
    while i < count {
        let ptr = unsafe { *names.add(i) };
        if !common::valid::<u8>(ptr.cast(), 1) {
            return 1;
        }
        let mut buf = [0u8; MAX_METRIC_NAME_LEN];
        let Some(len) = (unsafe { read_cstr_bounded(ptr, &mut buf) }) else {
            return 27;
        };
        let Some(id) = buf.get(..len).and_then(find_metric) else {
            return 27;
        };
        let bit = formula_bit(id);
        if bit == 0 {
            return 27;
        }
        selected |= bit;
        if let Some((s, header)) = sample {
            let elapsed_ns = s.end.saturating_sub(s.start);
            // A post-read timestamp cannot bound the interval between polled reads.
            let wrap_risk = match id {
                31..=34 | 41 | 56 if header.session & SESSION_UNBOUNDED != 0 => true,
                41 | 56 => !lts_window_representable(header.peak_lts_sps, elapsed_ns),
                // Missing peaks retain the zero percentage for legacy images.
                31 => {
                    header.peak_lts_sps != 0
                        && !lts_window_representable(header.peak_lts_sps, elapsed_ns)
                }
                32..=34 => {
                    header.peak_dram_bps != 0
                        && !dram_window_representable(header.peak_dram_bps, elapsed_ns)
                }
                _ => false,
            };
            if wrap_risk {
                return 27;
            }
            let (num, den) = eval_formula(
                id,
                &s.delta,
                s.peak_warps,
                elapsed_ns,
                s.reserved,
                header.peak_dram_bps,
                header.peak_lts_sps,
            );
            if let Some(dst) = result.get_mut(i) {
                *dst = num as f64 / den as f64;
            }
        }
        i += 1;
    }
    if sample.is_some() {
        let available = *mask as u32;
        if (MetricPlan { mask: selected }).dependencies() & !available != 0 {
            return 27;
        }
        unsafe { copy_nonoverlapping(result.as_ptr(), values, count) };
    }
    *mask = selected;
    0
}

fn capacity_of(image: *const u8, bytes: usize) -> Option<usize> {
    common::valid::<u8>(image, bytes)
        .then(|| profiler_image_capacity(bytes))
        .flatten()
}

unsafe fn image_info(data: *const u8, bytes: usize) -> Option<(ImageHeader, usize, usize)> {
    if !common::valid(data, bytes) {
        return None;
    }
    let (size, cap) = profiler_image_layout(bytes)?;
    let header = if size == PM_HEADER_SIZE_V1 {
        let old = unsafe { data.cast::<ImageHeaderV1>().read_unaligned() };
        ImageHeader {
            plan: old.plan,
            count: u32::try_from(old.count).ok()?,
            session: 0,
            peak_dram_bps: 0,
            peak_lts_sps: 0,
        }
    } else {
        unsafe { data.cast::<ImageHeader>().read_unaligned() }
    };
    profiler_image_header_valid_for(
        size,
        header.plan.signature,
        header.plan.mask,
        header.count as usize,
        cap,
    )
    .then_some((header, cap, size))
}

unsafe fn read_sample(
    data: *const u8,
    bytes: usize,
    index: usize,
) -> Option<(CounterSample, ImageHeader)> {
    let (header, _, size) = unsafe { image_info(data, bytes) }?;
    if index >= header.count as usize {
        return None;
    }
    let off = profiler_sample_offset_in(size, index)?;
    let sample = unsafe { data.add(off).cast::<CounterSample>().read_unaligned() };
    Some((sample, header))
}

unsafe extern "C" fn pm_clock() -> u64 {
    ffi::clock_ns(CLOCK_MONOTONIC_RAW)
}

unsafe fn take_snapshot(reader: &Reader, ordinal: u32, out: &mut FullSnapshot) -> c_int {
    if let Some(full) = reader.full {
        return unsafe { full(ordinal, pm_clock, out) };
    }
    let Some(basic_fn) = reader.basic else {
        return -ENODEV;
    };
    let mut basic = Snapshot::default();
    let rc = unsafe { basic_fn(ordinal, pm_clock, &mut basic) };
    if rc == 0 {
        *out = FullSnapshot {
            time: basic.time,
            ..FullSnapshot::default()
        };
        let mut i = 0usize;
        while i < 5 {
            if let (Some(dst), Some(src)) = (out.words.get_mut(i), basic.words.get(i)) {
                *dst = *src;
            }
            i += 1;
        }
    }
    rc
}

unsafe fn close_reader(reader: &Reader, ctrl: &CtrlState, ordinal: u32) -> c_int {
    if ctrl.peaks_ok {
        if let Some(close) = reader.close_gen {
            return unsafe { close(ordinal, ctrl.peak_gen) };
        }
    }
    match reader.close {
        Some(f) => unsafe { f(ordinal) },
        None => 0,
    }
}

fn load_snap_fns(r: &mut Reader) {
    unsafe {
        r.full = fn_from_ptr(ffi::load_rupti_sym(&SYM_FULL, c"rupti_pm_snapshot_full"));
        r.basic = fn_from_ptr(ffi::load_rupti_sym(&SYM_BASIC, c"rupti_pm_snapshot"));
    }
}

fn load_generation_drain() -> *mut c_void {
    let status = ffi::load_rupti_sym(
        &SYM_STREAM_DRAIN_STATUS_GEN,
        c"rupti_pm_stream_drain_status_gen",
    );
    if status.is_null() {
        ffi::load_rupti_sym(&SYM_STREAM_DRAIN_GEN, c"rupti_pm_stream_drain_gen")
    } else {
        status
    }
}

unsafe fn try_auto_open(r: &mut Reader, ordinal: u32, peaks: &mut [u64; 3]) -> c_int {
    let close_gen;
    unsafe {
        let has_peaks = !ffi::load_rupti_sym(&SYM_PEAKS, c"rupti_pm_peaks").is_null();
        r.auto_open_peaks = if has_peaks {
            fn_from_ptr(ffi::load_rupti_sym(
                &SYM_AUTO_OPEN_PEAKS,
                c"rupti_pm_auto_open_peaks",
            ))
        } else {
            None
        };
        close_gen = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_CLOSE_GEN,
            c"rupti_pm_auto_close_gen",
        ));
        r.stream_start_gen = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_STREAM_START_GEN,
            c"rupti_pm_stream_start_gen",
        ));
        r.stream_stop_gen = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_STREAM_STOP_GEN,
            c"rupti_pm_stream_stop_gen",
        ));
        r.stream_drain_gen = fn_from_ptr(load_generation_drain());
    }
    let (start, stop): (Option<UnitDevFn>, Option<UnitDevFn>) = unsafe {
        (
            fn_from_ptr(ffi::load_rupti_sym(&SYM_AUTO_OPEN, c"rupti_pm_auto_open")),
            fn_from_ptr(ffi::load_rupti_sym(&SYM_AUTO_CLOSE, c"rupti_pm_auto_close")),
        )
    };
    // A generation-only close needs an atomic open returning its identity.
    if stop.is_none() && (close_gen.is_none() || r.auto_open_peaks.is_none()) {
        return -ENODEV;
    }
    let rc = if let Some(open) = r.auto_open_peaks {
        let status = unsafe { open(ordinal, peaks) };
        if status == 0 && peaks[2] == 0 {
            if let Some(stop_fn) = stop {
                unsafe { stop_fn(ordinal) };
            }
            return -ENODEV;
        }
        status
    } else if let Some(open) = start {
        unsafe { open(ordinal) }
    } else {
        return -ENODEV;
    };
    if rc == 0 {
        r.close = stop;
        r.close_gen = close_gen;
    }
    rc
}

unsafe fn open_reader(
    ordinal: u32,
    cfg: &mut RunConfig,
    ctrl: &mut CtrlState,
    peaks: &mut [u64; 3],
) -> c_int {
    let mut r = Reader::empty();
    load_snap_fns(&mut r);
    if r.full.is_none() && r.basic.is_none() {
        let lib = ffi::dlopen_local_nodelete(c"librupti.so");
        if lib.is_null() {
            let denied = ffi::access_rw(c"/dev/nvidiactl") != 0
                && unsafe { *common::__errno_location() } == EACCES;
            return if denied { 35 } else { 27 };
        }
        load_snap_fns(&mut r);
        unsafe { ffi::dlclose_handle(lib) };
        if r.full.is_none() && r.basic.is_none() {
            return 27;
        }
    }
    let mut reading = FullSnapshot::default();
    let mut rc = unsafe {
        r.stream_start = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_STREAM_START,
            c"rupti_pm_stream_start",
        ));
        r.stream_stop = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_STREAM_STOP,
            c"rupti_pm_stream_stop",
        ));
        r.stream_drain = fn_from_ptr(ffi::load_rupti_sym(
            &SYM_STREAM_DRAIN,
            c"rupti_pm_stream_drain",
        ));
        take_snapshot(&r, ordinal, &mut reading)
    };
    if rc == -ENODEV {
        rc = unsafe { try_auto_open(&mut r, ordinal, peaks) };
        if rc == -17 {
            return 13; // Retry the snapshot to borrow the concurrent opener's collector.
        }
    }
    cfg.reader = r;
    ctrl.available = if r.owns_collector() || reading.peak_warps != 0 {
        PM_ALL_METRICS
    } else {
        PM_BASIC_METRICS
    };
    if rc == 0 {
        let query: Option<extern "C" fn(u32, u64) -> i32> = unsafe {
            fn_from_ptr(ffi::load_rupti_sym(
                &SYM_SUPPORTED,
                c"rupti_pm_supported_counters",
            ))
        };
        if let Some(query) = query {
            let supported = query(ordinal, peaks[2]);
            if supported < 0 {
                // A successful auto-open still owns the collector on query failure.
                if r.close.is_some() || r.close_gen.is_some() {
                    cfg.device = ordinal;
                    if unsafe { capture_owned_peaks(cfg, ctrl, *peaks) } == 0 {
                        ctrl.pending_close = true;
                        unsafe { retry_pending_close(cfg, ctrl) };
                    }
                }
                return profiler_pm_status(supported);
            }
            ctrl.available &= supported as u32;
        }
    }
    profiler_pm_status(rc)
}

unsafe fn publish_sample(slot: &ProfilerSlot, sample: &CounterSample) {
    let cfg = unsafe { &*slot.cfg.get() };
    if cfg.ring.is_null() || cfg.capacity == 0 {
        return;
    }
    let n = slot.published.load(Ordering::SeqCst);
    let mut words = [0u64; SAMPLE_WORDS];
    let cell = unsafe {
        copy_nonoverlapping(
            (sample as *const CounterSample).cast::<u8>(),
            words.as_mut_ptr().cast::<u8>(),
            PM_SAMPLE_SIZE,
        );
        &*cfg.ring.add(SampleRing::index(n, cfg.capacity) as usize)
    };
    cell.sequence.store(0, Ordering::SeqCst);
    let mut i = 0usize;
    while i < SAMPLE_WORDS {
        if let (Some(dst), Some(src)) = (cell.words.get(i), words.get(i)) {
            dst.store(*src, Ordering::SeqCst);
        }
        i += 1;
    }
    let next = n.wrapping_add(1);
    cell.sequence.store(next, Ordering::SeqCst);
    slot.published.store(next, Ordering::SeqCst);
}

unsafe fn copy_sample(slot: &ProfilerSlot, ctrl: &mut CtrlState, out: *mut u8) -> bool {
    let cfg = unsafe { &*slot.cfg.get() };
    if cfg.ring.is_null() || cfg.capacity == 0 {
        return false;
    }
    let seq = ctrl.consumed;
    let cell = unsafe { &*cfg.ring.add(SampleRing::index(seq, cfg.capacity) as usize) };
    let expect = seq.wrapping_add(1);
    if cell.sequence.load(Ordering::SeqCst) != expect {
        return false;
    }
    let mut words = [0u64; SAMPLE_WORDS];
    let mut i = 0usize;
    while i < SAMPLE_WORDS {
        if let (Some(dst), Some(src)) = (words.get_mut(i), cell.words.get(i)) {
            *dst = src.load(Ordering::SeqCst);
        }
        i += 1;
    }
    if cell.sequence.load(Ordering::SeqCst) != expect {
        return false;
    }
    unsafe { copy_nonoverlapping(words.as_ptr().cast::<u8>(), out, PM_SAMPLE_SIZE) };
    ctrl.consumed = expect;
    true
}

unsafe fn collect_sample(slot: &ProfilerSlot, reprime: bool) -> c_int {
    let (cfg, prev) = unsafe { (&*slot.cfg.get(), &mut *slot.previous.get()) };
    let mut current = FullSnapshot::default();
    let rc = unsafe { take_snapshot(&cfg.reader, cfg.device, &mut current) };
    if rc != 0 {
        return profiler_pm_status(rc);
    }
    if current.time < prev.time || current.peak_warps != prev.peak_warps {
        return 27;
    }
    if reprime {
        // A borrowed collector may have changed during a busy tick.
        *prev = current;
        return 0;
    }
    if current.time == prev.time {
        return 0;
    }
    let sample = CounterSample {
        start: prev.time,
        end: current.time,
        delta: profiler_sample_deltas(&prev.words, &current.words),
        peak_warps: current.peak_warps,
        reserved: current.reserved,
    };
    unsafe { publish_sample(slot, &sample) };
    *prev = current;
    0
}

unsafe extern "C" fn sample_worker(arg: *mut c_void) -> *mut c_void {
    const STOP_POLL_NS: u64 = 2_000_000;
    let slot = unsafe { &*arg.cast::<ProfilerSlot>() };
    let interval = unsafe { (*slot.cfg.get()).interval };
    let mut deadline = ffi::clock_ns(CLOCK_MONOTONIC);
    while !slot.quit.load(Ordering::SeqCst) && !ffi::in_fork_child() {
        deadline = deadline.wrapping_add(interval);
        // Poll for Stop without moving the absolute sampling deadline.
        let rc = loop {
            let now = ffi::clock_ns(CLOCK_MONOTONIC);
            let until = deadline.min(now.saturating_add(STOP_POLL_NS));
            let wake = ffi::Timespec {
                tv_sec: (until / 1_000_000_000) as i64,
                tv_nsec: (until % 1_000_000_000) as i64,
            };
            let rc = ffi::sleep_abs(CLOCK_MONOTONIC, TIMER_ABSTIME, &wake);
            if slot.quit.load(Ordering::SeqCst) || ffi::in_fork_child() {
                return null_mut();
            }
            if rc != EINTR && (rc != 0 || until == deadline) {
                break rc;
            }
        };
        let rc = if rc != 0 {
            27
        } else {
            unsafe { collect_sample(slot, slot.reprime.load(Ordering::SeqCst)) }
        };
        if rc == 13 {
            slot.reprime.store(true, Ordering::SeqCst);
        } else if rc != 0 {
            slot.error.store(rc, Ordering::SeqCst);
            break;
        } else {
            slot.reprime.store(false, Ordering::SeqCst);
        }
        deadline = profiler_deadline_catchup(deadline, ffi::clock_ns(CLOCK_MONOTONIC), interval);
    }
    null_mut()
}

unsafe fn release_ring(slot: &ProfilerSlot) {
    let (cfg, ctrl) = unsafe { (&mut *slot.cfg.get(), &mut *slot.ctrl.get()) };
    if !cfg.ring.is_null() {
        let bytes = (cfg.capacity as usize).wrapping_mul(size_of::<SampleCell>());
        unsafe { ffi::munmap_anon(cfg.ring.cast(), bytes) };
        cfg.ring = null_mut();
    }
    if !ctrl.dma_batch.is_null() {
        unsafe {
            ffi::munmap_anon(
                ctrl.dma_batch.cast(),
                DMA_DRAIN_BATCH * size_of::<FullSnapshot>(),
            )
        };
        ctrl.dma_batch = null_mut();
    }
    ctrl.dma_stream = false;
    ctrl.dma_more = false;
    ctrl.dma_ov_empty = false;
    slot.reprime.store(false, Ordering::SeqCst);
    // Disable still needs the collector identity after the final Decode.
    ctrl.peak_pending = false;
    ctrl.session = 0;
    ctrl.peak_lts_sps = 0;
    ctrl.stopped = false;
}

unsafe fn drain_round(
    cfg: &RunConfig,
    ctrl: &mut CtrlState,
    drain: StreamDrainFn,
    limit: usize,
    count: &mut usize,
    overflow: &mut c_int,
) -> c_int {
    if ctrl.peak_gen != 0 {
        if let Some(read) = cfg.reader.stream_drain_gen {
            let mut lts_peak = 0;
            let rc = unsafe {
                read(
                    cfg.device,
                    ctrl.peak_gen,
                    ctrl.dma_batch,
                    limit,
                    count,
                    overflow,
                    &mut lts_peak,
                )
            };
            if rc == 0 {
                ctrl.peak_lts_sps = ctrl.peak_lts_sps.max(lts_peak);
            }
            return rc;
        }
    }
    unsafe { drain(cfg.device, ctrl.dma_batch, limit, count, overflow) }
}

unsafe fn drain_dma_samples(
    slot: &ProfilerSlot,
    check_owner: bool,
    overflow_out: &mut bool,
    more_out: &mut bool,
    drained_out: &mut bool,
) -> c_int {
    *more_out = false;
    *drained_out = false;
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &mut *slot.ctrl.get()) };
    let Some(drain) = cfg.reader.stream_drain else {
        return 0;
    };
    if !ctrl.dma_stream
        || ctrl.dma_batch.is_null()
        || ctrl.dma_terminal
        || (ctrl.stopped && !ctrl.dma_more)
    {
        return 0;
    }
    let prev = unsafe { &mut *slot.previous.get() };
    // A full ring or a spent budget defers the tail. Retry an empty stopped overflow once.
    *more_out = true;
    let mut round = 0usize;
    while round < DMA_DRAIN_ROUNDS {
        let limit = profiler_dma_limit(
            cfg.capacity,
            slot.published.load(Ordering::SeqCst),
            ctrl.consumed,
            ctrl.dma_primed,
        );
        if limit == 0 {
            break;
        }
        // An earlier round may have raced a close and reopen on this ordinal.
        if check_owner {
            if let Err(rc) = checked_peaks(ctrl, cfg.device) {
                return profiler_pm_status(rc);
            }
        }
        let (mut count, mut ov) = (0usize, 0 as c_int);
        let rc = unsafe { drain_round(cfg, ctrl, drain, limit, &mut count, &mut ov) };
        if rc != 0 {
            return profiler_pm_status(rc);
        }
        *drained_out |= count != 0;
        if ov != 0 {
            *overflow_out = true;
            ctrl.dma_primed = false;
        }
        let capped = count.min(limit);
        let mut i = 0usize;
        while i < capped {
            let item = unsafe { ctrl.dma_batch.add(i).read() };
            if !ctrl.dma_primed {
                *prev = item;
                ctrl.dma_primed = true;
            } else if item.time > prev.time {
                let sample = CounterSample {
                    start: prev.time,
                    end: item.time,
                    delta: profiler_sample_deltas(&prev.words, &item.words),
                    peak_warps: item.peak_warps,
                    reserved: item.reserved,
                };
                unsafe { publish_sample(slot, &sample) };
                *prev = item;
            }
            i += 1;
        }
        // A terminal batch can carry committed snapshots. The collector
        // may already belong to a new stream, even after a full batch.
        if ov == TERMINAL_GAP {
            ctrl.dma_terminal = true;
            ctrl.dma_ov_empty = false;
            *more_out = false;
            break;
        }
        if count < limit {
            match (ov, ctrl.stopped, count) {
                // A stopped short read can be a committed prefix before a fault.
                (0, true, 1..) => {}
                (0, _, _) => {
                    ctrl.dma_ov_empty = false;
                    *more_out = false;
                    break;
                }
                (_, true, 0) => {
                    ctrl.dma_ov_empty = !ctrl.dma_ov_empty;
                    *more_out = ctrl.dma_ov_empty;
                    break;
                }
                _ => {
                    ctrl.dma_ov_empty = false;
                    break;
                }
            }
        }
        ctrl.dma_ov_empty = false;
        round += 1;
    }
    0
}

// An owned ordinal may have been closed and reopened since Enable.
fn checked_peaks(ctrl: &CtrlState, device: u32) -> Result<[u64; 3], i32> {
    match image_peaks(device) {
        Ok([dram, _, generation])
            if ctrl.peaks_ok && (generation != ctrl.peak_gen || dram != ctrl.peak_dram_bps) =>
        {
            Err(-ENODEV)
        }
        result => result,
    }
}

// Stop and Decode only pull when no earlier batch is awaiting a peak.
unsafe fn pull_dma_samples(slot: &ProfilerSlot, _decoding: bool) -> c_int {
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &*slot.ctrl.get()) };
    if ctrl.dma_terminal || (ctrl.stopped && !ctrl.dma_more) {
        return 0;
    }
    // A generation-bound drain returns its own peak under the collector lock.
    let check_owner = ctrl.peaks_ok && cfg.reader.stream_drain_gen.is_none();
    // Commit successful rounds even if a later read failed.
    let (mut overflow, mut more, mut drained) = (false, false, false);
    let rc =
        unsafe { drain_dma_samples(slot, check_owner, &mut overflow, &mut more, &mut drained) };
    let ctrl = unsafe { &mut *slot.ctrl.get() };
    ctrl.dma_overflow |= overflow;
    ctrl.dma_more = more;
    // Overflow alone and an empty stopped tail also require confirmation.
    if check_owner && (drained || overflow || (ctrl.stopped && !more)) {
        ctrl.peak_pending = true;
    }
    rc
}

// Legacy readers have no identity to verify.
fn collector_status(ctrl: &CtrlState, device: u32) -> i32 {
    if !ctrl.peaks_ok {
        return 0;
    }
    match checked_peaks(ctrl, device) {
        Ok(_) => 0,
        Err(rc) => rc,
    }
}

unsafe fn stop_stream(reader: &Reader, device: u32, generation: u64) -> c_int {
    if generation != 0 {
        if let Some(stop) = reader.stream_stop_gen {
            return unsafe { stop(device, generation) };
        }
    }
    match reader.stream_stop {
        Some(stop) => unsafe { stop(device) },
        None => -38,
    }
}

// Keep the backend errno until Disable can distinguish loss from a retryable failure.
unsafe fn stop_worker(slot: &ProfilerSlot, disabling: bool, unloading: bool) -> c_int {
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &mut *slot.ctrl.get()) };
    if ffi::in_fork_child() {
        if ctrl.running {
            // The worker thread does not exist in the child: never join it,
            // dlclose its inherited pin, or stop the parent's DMA stream.
            ctrl.running = false;
            ctrl.worker = 0;
            ctrl.worker_pin = null_mut();
            ctrl.stopped = true;
            ctrl.dma_more = false;
        }
        return 0;
    }
    if ctrl.running {
        if ctrl.dma_stream {
            // A terminal gap retires this stream even if Stop failed or ran
            // externally. The same collector generation can already be reused.
            if !ctrl.dma_terminal {
                // During teardown peaks can be busy until stop completes. A checked
                // stop validates ownership under the slot lock even while closing.
                if ctrl.peaks_ok
                    && (cfg.reader.stream_stop_gen.is_none()
                        || (!disabling && ctrl.config.mask & PM_PEAK_SLOT_MASK != 0))
                {
                    let status = collector_status(ctrl, cfg.device);
                    if status != 0 {
                        return status;
                    }
                }
                let rc = unsafe { stop_stream(&cfg.reader, cfg.device, ctrl.peak_gen) };
                if rc != 0 {
                    return rc;
                }
            }
        } else {
            slot.quit.store(true, Ordering::SeqCst);
            if unsafe { ffi::thread_join(ctrl.worker) } != 0 {
                return -16;
            }
            // Clear the handle so a retryable Disable failure never
            // leaves a stale thread id behind.
            ctrl.worker = 0;
            // Never recurse into dlclose from the ELF finalizer.
            if !unloading && !ctrl.worker_pin.is_null() {
                unsafe { ffi::dlclose_handle(ctrl.worker_pin) };
            }
            ctrl.worker_pin = null_mut();
        }
        // A busy pre-close check can leave this ring available for Decode.
        ctrl.stopped = true;
        ctrl.dma_more = ctrl.dma_stream & !ctrl.dma_terminal;
        ctrl.running = false;
    }
    0
}

// A missing snapshot callback cannot establish that the collector is gone.
fn legacy_collector_missing(cfg: &RunConfig) -> bool {
    if cfg.reader.full.is_none() && cfg.reader.basic.is_none() {
        return false;
    }
    let mut snapshot = FullSnapshot::default();
    unsafe { take_snapshot(&cfg.reader, cfg.device, &mut snapshot) == -ENODEV }
}

fn cleanup_status(ctrl: &CtrlState, cfg: &RunConfig, rc: c_int) -> c_int {
    // The bound close checks ownership under the slot lock, even with DMA still running.
    if rc == 0 && ctrl.peaks_ok && cfg.reader.close_gen.is_some() {
        return 0;
    }
    if rc == -ENODEV && !ctrl.peaks_ok && legacy_collector_missing(cfg) {
        return -ENODEV;
    }
    collector_status(ctrl, cfg.device)
}

unsafe fn disable_pm_slot(slot: &ProfilerSlot, unloading: bool) -> c_int {
    let stop_rc = unsafe { stop_worker(slot, true, unloading) };
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &mut *slot.ctrl.get()) };
    // An external close can leave peaks busy, blocking unchecked stop.
    // Let close_gen stop DMA under the slot lock. Keep running set until
    // the close succeeds or the identity check confirms loss.
    let rc = if stop_rc == -EBUSY
        && ctrl.dma_stream
        && ctrl.running
        && ctrl.peaks_ok
        && cfg.reader.stream_stop_gen.is_none()
        && cfg.reader.close_gen.is_some()
    {
        0
    } else {
        stop_rc
    };
    if rc != 0 && rc != -ENODEV {
        return profiler_pm_status(rc);
    }
    // Even ENODEV can come from the ioctl while the original client is live.
    let owner = cleanup_status(ctrl, cfg, rc);
    if owner == 0 {
        if rc != 0 {
            return profiler_pm_status(rc);
        }
        // Keep the handle and identity for Disable or Finalize on any
        // unconfirmed failure, including ENODEV followed by busy peaks.
        ctrl.pending_close = true;
        let close_rc = unsafe { close_reader(&cfg.reader, ctrl, cfg.device) };
        if close_rc == -ENODEV {
            let status = cleanup_status(ctrl, cfg, close_rc);
            if status != -ENODEV {
                return profiler_pm_status(if status == 0 { close_rc } else { status });
            }
        } else if close_rc != 0 {
            return profiler_pm_status(close_rc);
        }
    } else if owner != -ENODEV {
        return profiler_pm_status(owner);
    }
    unsafe { release_ring(slot) };
    unsafe { *slot.ctrl.get() = CtrlState::new() };
    slot.object.store(null_mut(), Ordering::Release);
    0
}

// No handle was published. Preserve the reader and its identity until
// the provider acknowledges the close or we confirm collector loss.
unsafe fn retry_pending_close(cfg: &mut RunConfig, ctrl: &mut CtrlState) -> c_int {
    if ctrl.pending_close {
        let owner = if ctrl.peaks_ok && cfg.reader.close_gen.is_none() {
            collector_status(ctrl, cfg.device)
        } else {
            0
        };
        if owner == 0 {
            let rc = unsafe { close_reader(&cfg.reader, ctrl, cfg.device) };
            if rc == -ENODEV {
                let status = cleanup_status(ctrl, cfg, rc);
                if status != -ENODEV {
                    return profiler_pm_status(if status == 0 { rc } else { status });
                }
            } else if rc != 0 {
                return profiler_pm_status(rc);
            }
        } else if owner != -ENODEV {
            return profiler_pm_status(owner);
        }
        *ctrl = CtrlState::new();
        cfg.reader = Reader::empty();
    }
    0
}

// The caller holds p.busy, including for unpublished readers.
unsafe fn cleanup_pm_slot_locked(p: &ProfilerSlot, unloading: bool) -> c_int {
    if !p.object.load(Ordering::Acquire).is_null() {
        unsafe { disable_pm_slot(p, unloading) }
    } else {
        unsafe { retry_pending_close(&mut *p.cfg.get(), &mut *p.ctrl.get()) }
    }
}

// Deinitialize already owns every profiler and host slot.
unsafe fn profiler_cleanup_locked() -> c_int {
    if ffi::in_fork_child() {
        return 0;
    }
    let mut rc = 0;
    for p in &PROFILERS {
        let status = unsafe { cleanup_pm_slot_locked(p, false) };
        if rc == 0 {
            rc = status;
        }
    }
    for h in &HOSTS {
        h.object.store(null_mut(), Ordering::Release);
    }
    finish_cleanup(rc)
}

pub(crate) fn profiler_cleanup() -> c_int {
    if ffi::in_fork_child() {
        return 0;
    }
    let mut rc = crate::pc_sampling::pc_sampling_cleanup();
    for p in &PROFILERS {
        let status = if p.busy.swap(true, Ordering::AcqRel) {
            12
        } else {
            let status = unsafe { cleanup_pm_slot_locked(p, false) };
            p.busy.store(false, Ordering::Release);
            status
        };
        if rc == 0 {
            rc = status;
        }
    }
    for h in &HOSTS {
        if h.busy.swap(true, Ordering::AcqRel) {
            if rc == 0 {
                rc = 12;
            }
        } else {
            h.object.store(null_mut(), Ordering::Release);
            h.busy.store(false, Ordering::Release);
        }
    }
    finish_cleanup(rc)
}

fn finish_cleanup(rc: c_int) -> c_int {
    if rc == 0 {
        PROFILER_INITIALIZED.store(false, Ordering::SeqCst);
    }
    rc
}

const SHUTDOWN_RETRIES: usize = 8;
const SHUTDOWN_RETRY_NS: u64 = 1_000_000;

// Only the destructor has no caller left to retry a transient failure.
unsafe fn shutdown_pm_slot_locked(p: &ProfilerSlot) {
    let mut attempt = 0usize;
    let mut status = 0;
    while attempt < SHUTDOWN_RETRIES {
        status = unsafe { cleanup_pm_slot_locked(p, true) };
        if status != 13 {
            break;
        }
        attempt += 1;
        if attempt < SHUTDOWN_RETRIES {
            let until = ffi::clock_ns(CLOCK_MONOTONIC).saturating_add(SHUTDOWN_RETRY_NS);
            let wake = ffi::Timespec {
                tv_sec: (until / 1_000_000_000) as i64,
                tv_nsec: (until % 1_000_000_000) as i64,
            };
            let _ = ffi::sleep_abs(CLOCK_MONOTONIC, TIMER_ABSTIME, &wake);
        }
    }
    if status != 0 {
        let ctrl = unsafe { &*p.ctrl.get() };
        // An unjoined worker retains its pin and can still read cfg and write the ring.
        if !ctrl.running || ctrl.dma_stream {
            unsafe {
                release_ring(p);
                (*p.cfg.get()).reader = Reader::empty();
            }
        }
        unsafe { *p.ctrl.get() = CtrlState::new() };
        p.object.store(null_mut(), Ordering::Release);
    }
}

pub(crate) fn profiler_shutdown() {
    if ffi::in_fork_child() {
        PROFILER_INITIALIZED.store(false, Ordering::SeqCst);
        return;
    }
    for p in &PROFILERS {
        if !p.busy.swap(true, Ordering::AcqRel) {
            unsafe { shutdown_pm_slot_locked(p) };
            p.busy.store(false, Ordering::Release);
        }
    }
    for h in &HOSTS {
        if !h.busy.swap(true, Ordering::AcqRel) {
            h.object.store(null_mut(), Ordering::Release);
            h.busy.store(false, Ordering::Release);
        }
    }
    PROFILER_INITIALIZED.store(false, Ordering::SeqCst);
}

// --- Operation handlers ---

unsafe fn op_initialize(_slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    PROFILER_INITIALIZED.store(true, Ordering::SeqCst);
    0
}

unsafe fn op_deinitialize(_slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    let mut n = 0usize;
    for slot in HOSTS.iter().chain(PROFILERS.iter()) {
        if slot.busy.swap(true, Ordering::AcqRel) {
            break;
        }
        n += 1;
    }
    let rc = if n == PM_MAX_HOSTS + PM_MAX_GPUS {
        unsafe { profiler_cleanup_locked() }
    } else {
        12
    };
    for slot in HOSTS.iter().chain(PROFILERS.iter()).take(n) {
        slot.busy.store(false, Ordering::Release);
    }
    rc
}

unsafe fn op_chips(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetSupportedChips>() };
    p.pp_chip_names = SUPPORTED_CHIPS.as_ptr().cast();
    p.num_chips = SUPPORTED_CHIPS.len();
    0
}

unsafe fn op_base_metrics(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetBaseMetrics>() };
    let Some(group) = METRICS.get(p.metric_type as usize) else {
        return 1;
    };
    p.pp_metric_names = group.names.as_ptr().cast();
    p.num_metrics = group.names.len();
    0
}

unsafe fn op_sub_metrics(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetSubMetrics>() };
    let Some(group) = METRICS.get(p.metric_type as usize) else {
        return 1;
    };
    if p.p_metric_name.is_null() {
        return 1;
    }
    let mut buf = [0u8; MAX_METRIC_NAME_LEN];
    let Some(name) =
        (unsafe { read_cstr_bounded(p.p_metric_name, &mut buf) }).and_then(|n| buf.get(..n))
    else {
        return 17;
    };
    let Some(metric) = group.metrics.iter().find(|m| m.base.to_bytes() == name) else {
        return 17;
    };
    p.pp_sub_metrics = metric.suffixes.as_ptr().cast();
    p.num_of_submetrics = metric.suffixes.len();
    0
}

unsafe fn op_metric_properties(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    // CUDA 12.9's STRUCT_SIZE ends at metric_type, before four bytes of padding.
    let p = raw.cast::<ProfilerHostGetMetricProperties>();
    let name = unsafe { addr_of!((*p).p_metric_name).read() };
    if name.is_null() {
        return 1;
    }
    let mut buf = [0u8; MAX_METRIC_NAME_LEN];
    let Some((kind, metric, variant)) = (unsafe { read_cstr_bounded(name, &mut buf) })
        .and_then(|n| buf.get(..n))
        .and_then(|name| lookup_metric(name, true))
    else {
        return 17;
    };
    let dimension = match variant {
        Some(3 | 5 | 21 | 31..=34 | 44) => c"percent",
        Some(23 | 38 | 43 | 46) => c"cycle/second",
        Some(45) => c"warp/second",
        Some(39) => c"instruction/second",
        Some(40 | 41 | 53..=55) => c"sector/second",
        Some(24..=30 | 47 | 56 | 57) => c"byte/second",
        _ => metric.dimension,
    };
    unsafe {
        addr_of_mut!((*p).p_description).write(metric.description.as_ptr());
        addr_of_mut!((*p).p_hw_unit).write(metric.unit.as_ptr());
        addr_of_mut!((*p).p_dim_unit).write(dimension.as_ptr());
        addr_of_mut!((*p).metric_type).write(kind);
    }
    0
}

unsafe fn op_max_metrics(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetMaxNumHardwareMetricsPerPass>() };
    if !profiler_type_valid(p.profiler_type) {
        return 1;
    }
    if p.profiler_type == 0 {
        return 27;
    }
    if !p.p_chip_name.is_null() && unsafe { supported_chip(p.p_chip_name) }.is_none() {
        return 46;
    }
    p.max_metrics_per_pass = PM_COUNTER_SLOTS;
    0
}

unsafe fn op_range_name(_: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetRangeName>() };
    if p.p_counter_data_image.is_null() || p.counter_data_image_size == 0 {
        return 1;
    }
    // PM samples have no named ranges or caller-owned range strings.
    p.p_range_name = core::ptr::null();
    27
}

unsafe fn supported_chip(chip: *const c_char) -> Option<usize> {
    let mut buf = [0u8; MAX_METRIC_NAME_LEN];
    let len = unsafe { read_cstr_bounded(chip, &mut buf) }?;
    let name = buf.get(..len)?;
    // Keep accepting the spelling returned by earlier host discovery.
    let name = if name == b"GB103" { b"GB203" } else { name };
    SUPPORTED_CHIPS
        .iter()
        .position(|chip| unsafe { CStr::from_ptr(chip.0) }.to_bytes() == name)
}

unsafe fn op_host_init(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (slot, p) = unsafe { (&*slot, &mut *raw.cast::<ProfilerHostInitialize>()) };
    if p.profiler_type != 1 {
        return 27;
    }
    if !common::valid::<u8>(p.p_chip_name.cast(), 1)
        || (p.p_chip_name as usize) < 4096
        || unsafe { *p.p_chip_name } == 0
    {
        return 1;
    }
    let Some(chip) = (unsafe { supported_chip(p.p_chip_name) }) else {
        return 46;
    };
    // The host ABI has no length field. A supplied availability image
    // points to one complete, potentially unaligned wire record.
    let image = p.p_counter_availability_image;
    let chip_mask = chip_supported_mask(chip);
    let available = if image.is_null() {
        chip_mask
    } else {
        if !common::valid::<u8>(image, size_of::<WirePlan>()) {
            return 1;
        }
        let plan = unsafe { image.cast::<WirePlan>().read_unaligned() };
        if plan.signature != PLAN_SIGNATURE || plan.mask & !PM_ALL_METRICS != 0 {
            return 27;
        }
        plan.mask & chip_mask
    };
    if !slot.object.load(Ordering::Acquire).is_null() {
        return 12;
    }
    let obj = ffi::next_serial() as *mut c_void;
    let ctrl = unsafe { &mut *slot.ctrl.get() };
    ctrl.plan = MetricPlan { mask: 0 };
    ctrl.available = available;
    slot.object.store(obj, Ordering::Release);
    p.p_host_object = obj;
    0
}

unsafe fn op_host_release(slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    unsafe { (*slot).object.store(null_mut(), Ordering::Release) };
    0
}

unsafe fn op_add_metrics(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (ctrl, p) = unsafe {
        (
            &mut *(*slot).ctrl.get(),
            &*raw.cast::<ProfilerHostConfigAddMetrics>(),
        )
    };
    let mut mask = 0u64;
    let rc = unsafe {
        select_metrics(
            p.pp_metric_names,
            p.num_metrics,
            &mut mask,
            None,
            null_mut(),
        )
    };
    if rc == 0 {
        let combined = MetricPlan {
            mask: ctrl.plan.mask | mask,
        };
        if !combined.wire().feasible(ctrl.available) {
            return 27;
        }
        ctrl.plan = combined;
    }
    rc
}

unsafe fn op_config_size(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (ctrl, p) = unsafe {
        (
            &*(*slot).ctrl.get(),
            &mut *raw.cast::<ProfilerHostGetConfigImageSize>(),
        )
    };
    if ctrl.plan.mask == 0 {
        return 1;
    }
    p.config_image_size = size_of::<WirePlan>();
    0
}

unsafe fn op_config_image(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (ctrl, p) = unsafe {
        (
            &*(*slot).ctrl.get(),
            &*raw.cast::<ProfilerHostGetConfigImage>(),
        )
    };
    if ctrl.plan.mask == 0
        || p.config_image_size < size_of::<WirePlan>()
        || !common::valid::<u8>(p.p_config_image, size_of::<WirePlan>())
    {
        return 1;
    }
    let plan = ctrl.plan.wire();
    if !plan.feasible(ctrl.available) {
        return 27;
    }
    unsafe { p.p_config_image.cast::<WirePlan>().write_unaligned(plan) };
    0
}

unsafe fn op_passes(_slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<ProfilerHostGetNumOfPasses>() };
    if p.config_image_size != size_of::<WirePlan>()
        || !common::valid::<u8>(p.p_config_image, size_of::<WirePlan>())
    {
        return 1;
    }
    let plan = unsafe { p.p_config_image.cast::<WirePlan>().read_unaligned() };
    if !plan.feasible(PM_ALL_METRICS) {
        return 27;
    }
    p.num_of_passes = 1;
    0
}

unsafe fn op_evaluate(_slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &*raw.cast::<ProfilerHostEvaluateToGpuValues>() };
    let Some((sample, header)) = (unsafe {
        read_sample(
            p.p_counter_data_image,
            p.counter_data_image_size,
            p.range_index,
        )
    }) else {
        return 1;
    };
    let mut mask = header.plan.mask as u64;
    unsafe {
        select_metrics(
            p.pp_metric_names,
            p.num_metrics,
            &mut mask,
            Some((&sample, &header)),
            p.p_metric_values,
        )
    }
}

unsafe fn op_data_size(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (ctrl, p) = unsafe {
        (
            &*(*slot).ctrl.get(),
            &mut *raw.cast::<PmSamplingGetCounterDataSize>(),
        )
    };
    let Some(total_bytes) = profiler_data_size(p.max_samples) else {
        return 1;
    };
    let mut mask = 0u64;
    let rc =
        unsafe { select_metrics(p.p_metric_names, p.num_metrics, &mut mask, None, null_mut()) };
    if rc != 0 {
        return rc;
    }
    let deps = (MetricPlan { mask }).dependencies();
    if (deps & !ctrl.available) != 0 {
        return 27;
    }
    // Timestamps need no counter route. Borrowed readers supply snapshots.
    let cfg = unsafe { &*(*slot).cfg.get() };
    if cfg.reader.owns_collector() && deps != 0 && !periodic_mask_feasible(deps, ctrl.available) {
        return 27;
    }
    p.counter_data_size = total_bytes;
    0
}

unsafe fn op_init_data(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (ctrl, p) = unsafe {
        (
            &*(*slot).ctrl.get(),
            &*raw.cast::<PmSamplingCounterDataImageInitialize>(),
        )
    };
    if !profiler_valid_plan(ctrl.config.signature, ctrl.config.mask)
        || capacity_of(p.p_counter_data, p.counter_data_size).is_none()
    {
        return 1;
    }
    let header = ImageHeader {
        plan: WirePlan {
            signature: IMAGE_SIGNATURE_V2,
            mask: ctrl.config.mask,
        },
        count: 0,
        session: 0,
        peak_dram_bps: 0,
        peak_lts_sps: 0,
    };
    unsafe {
        p.p_counter_data
            .cast::<ImageHeader>()
            .write_unaligned(header)
    };
    0
}

unsafe fn op_data_info(_slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<PmSamplingGetCounterDataInfo>() };
    let Some((header, cap, _)) =
        (unsafe { image_info(p.p_counter_data_image, p.counter_data_image_size) })
    else {
        return 1;
    };
    p.num_total_samples = cap;
    p.num_populated_samples = header.count as usize;
    p.num_completed_samples = header.count as usize;
    0
}

unsafe fn op_sample_info(_slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let p = unsafe { &mut *raw.cast::<PmSamplingCounterDataGetSampleInfo>() };
    let Some((sample, _)) = (unsafe {
        read_sample(
            p.p_counter_data_image,
            p.counter_data_image_size,
            p.sample_index,
        )
    }) else {
        return 1;
    };
    p.start_timestamp = sample.start;
    p.end_timestamp = sample.end;
    0
}

unsafe fn write_availability(p: &mut PmSamplingGetCounterAvailability, mask: u32) -> c_int {
    let avail = WirePlan {
        signature: PLAN_SIGNATURE,
        mask,
    };
    if !p.p_counter_availability_image.is_null() {
        if p.counter_availability_image_size < size_of::<WirePlan>()
            || !common::valid::<u8>(p.p_counter_availability_image, size_of::<WirePlan>())
        {
            return 1;
        }
        unsafe {
            p.p_counter_availability_image
                .cast::<WirePlan>()
                .write_unaligned(avail)
        };
    }
    p.counter_availability_image_size = size_of::<WirePlan>();
    0
}

// Both temporary and published owners need the identity before using the reader.
unsafe fn capture_owned_peaks(cfg: &mut RunConfig, ctrl: &mut CtrlState, peaks: [u64; 3]) -> c_int {
    let identity = if cfg.reader.auto_open_peaks.is_some() {
        Ok(peaks)
    } else {
        image_peaks(cfg.device)
    };
    match identity {
        Ok([dram, _, generation]) => {
            ctrl.peak_gen = generation;
            ctrl.peak_dram_bps = dram;
            ctrl.peaks_ok = true;
        }
        Err(-38) => {} // Legacy provider without a peak query.
        Err(rc) => {
            if rc != -ENODEV {
                // Roll back once. Without an identity a retry could close a replacement.
                unsafe { close_reader(&cfg.reader, ctrl, cfg.device) };
            }
            *ctrl = CtrlState::new();
            cfg.reader = Reader::empty();
            return profiler_pm_status(rc);
        }
    }
    0
}

unsafe fn op_availability(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (slot, p) = unsafe { (&*slot, &mut *raw.cast::<PmSamplingGetCounterAvailability>()) };
    let ctrl = unsafe { &mut *slot.ctrl.get() };
    if !slot.object.load(Ordering::Acquire).is_null() {
        if ctrl.pending_close {
            return 13;
        }
        let status = collector_status(ctrl, p.device_index as u32);
        if status != 0 {
            return profiler_pm_status(status);
        }
        return unsafe { write_availability(p, ctrl.available) };
    }
    let cfg = unsafe { &mut *slot.cfg.get() };
    let pending = unsafe { retry_pending_close(cfg, ctrl) };
    if pending != 0 {
        return pending;
    }
    cfg.device = p.device_index as u32;
    let mut peaks = [0; 3];
    let rc = unsafe { open_reader(cfg.device, cfg, ctrl, &mut peaks) };
    if rc != 0 {
        return rc;
    }
    if cfg.reader.close.is_none() && cfg.reader.close_gen.is_none() {
        return unsafe { write_availability(p, ctrl.available) };
    }
    let identity = unsafe { capture_owned_peaks(cfg, ctrl, peaks) };
    if identity != 0 {
        return identity;
    }
    let status = unsafe { write_availability(p, ctrl.available) };
    ctrl.pending_close = true;
    let close_rc = unsafe { retry_pending_close(cfg, ctrl) };
    if close_rc != 0 {
        return close_rc;
    }
    status
}

unsafe fn op_enable_pm(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (slot, p) = unsafe { (&*slot, &mut *raw.cast::<PmSamplingEnable>()) };
    if !PROFILER_INITIALIZED.load(Ordering::SeqCst) {
        return 1;
    }
    if !slot.object.load(Ordering::Acquire).is_null() {
        return 12;
    }
    let dev = p.device_index as u32;
    let (cfg, ctrl) = unsafe { (&mut *slot.cfg.get(), &mut *slot.ctrl.get()) };
    let pending = unsafe { retry_pending_close(cfg, ctrl) };
    if pending != 0 {
        return pending;
    }
    let mut peaks = [0; 3];
    let rc = unsafe { open_reader(dev, cfg, ctrl, &mut peaks) };
    if rc != 0 {
        return rc;
    }
    cfg.device = dev;
    if cfg.reader.owns_collector() {
        let status = unsafe { capture_owned_peaks(cfg, ctrl, peaks) };
        if status != 0 {
            return status;
        }
    }
    let obj = ffi::next_serial() as *mut c_void;
    slot.object.store(obj, Ordering::Release);
    p.p_pm_sampling_object = obj;
    0
}

unsafe fn op_configure_pm(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let params = raw.cast::<PmSamplingSetConfig>();
    let (ctrl, interval, hw_buf, cfg_sz, p_cfg, trigger) = unsafe {
        (
            &mut *(*slot).ctrl.get(),
            addr_of!((*params).sampling_interval).read(),
            addr_of!((*params).hardware_buffer_size).read(),
            addr_of!((*params).config_size).read(),
            addr_of!((*params).p_config).read(),
            addr_of!((*params).trigger_mode).read(),
        )
    };
    if ctrl.pending_close {
        return 13;
    }
    if ctrl.running
        || ctrl.stopped
        || interval == 0
        || hw_buf == 0
        || cfg_sz != size_of::<WirePlan>()
        || !common::valid::<u8>(p_cfg, size_of::<WirePlan>())
    {
        return 1;
    }
    let plan = unsafe { p_cfg.cast::<WirePlan>().read_unaligned() };
    let interval = if trigger == 0 {
        let device = unsafe { (*(*slot).cfg.get()).device };
        let Some(khz) = crate::metadata::sysclk_khz(device) else {
            return 27;
        };
        let Some(ns) = sysclk_cycles_to_ns(interval, khz) else {
            return 1;
        };
        ns
    } else {
        interval
    };
    let (rc, cap) = profiler_configure_check(
        ctrl.running,
        ctrl.stopped,
        interval,
        hw_buf,
        plan.signature,
        plan.mask,
        trigger,
        ctrl.available,
    );
    if rc != 0 {
        return rc;
    }
    // Safe: `!ctrl.running` verified above, so no `sample_worker` aliases `cfg`.
    let cfg = unsafe { &mut *(*slot).cfg.get() };
    if cfg.reader.owns_collector() && !plan.feasible(ctrl.available) {
        return 27;
    }
    cfg.capacity = cap;
    cfg.interval = interval;
    ctrl.config = plan;
    0
}

unsafe fn start_stream(
    reader: &Reader,
    device: u32,
    interval: u64,
    generation: u64,
    required_mask: u32,
) -> c_int {
    if generation != 0 {
        if let Some(start_gen) = reader.stream_start_gen {
            return unsafe { start_gen(device, interval, generation, required_mask) };
        }
    }
    match reader.stream_start {
        Some(start) => unsafe { start(device, interval) },
        None => -38,
    }
}

unsafe fn start_continuous_backend(slot: &ProfilerSlot) -> c_int {
    let (reader, device, interval) = unsafe {
        let cfg = &*slot.cfg.get();
        (cfg.reader, cfg.device, cfg.interval)
    };
    let (generation, required_mask) = unsafe {
        let ctrl = &*slot.ctrl.get();
        (ctrl.peak_gen, ctrl.config.mask)
    };
    let owned = reader.owns_collector();
    let dma = owned && reader.stream_stop.is_some() && reader.stream_drain.is_some();
    let status = profiler_backend_status(owned, dma);
    if status != 0 {
        return status;
    }
    if dma {
        let bytes = DMA_DRAIN_BATCH * size_of::<FullSnapshot>();
        let batch = ffi::mmap_anon(bytes).cast::<FullSnapshot>();
        if batch.is_null() {
            return 8;
        }
        let rc = unsafe { start_stream(&reader, device, interval, generation, required_mask) };
        if rc != 0 {
            unsafe { ffi::munmap_anon(batch.cast(), bytes) };
            return profiler_pm_status(rc);
        }
        let ctrl = unsafe { &mut *slot.ctrl.get() };
        ctrl.dma_batch = batch;
        ctrl.dma_stream = true;
        return 0;
    }
    let arg = (slot as *const ProfilerSlot).cast_mut().cast::<c_void>();
    let mut worker = 0usize;
    let pin = ffi::pin_self_noload();
    if pin.is_null() {
        return 2;
    }
    if unsafe { ffi::thread_create(&mut worker, sample_worker, arg) } != 0 {
        unsafe { ffi::dlclose_handle(pin) };
        return 2;
    }
    let ctrl = unsafe { &mut *slot.ctrl.get() };
    ctrl.worker = worker;
    ctrl.worker_pin = pin;
    0
}

// A reload can reuse both the table address and the first serial number.
fn next_session_id(unbounded: bool) -> u32 {
    let mut buf = [0u8; 24];
    buf[..8].copy_from_slice(&(&PROFILERS as *const _ as u64).to_le_bytes());
    buf[8..16].copy_from_slice(&(ffi::next_serial() as u64).to_le_bytes());
    buf[16..].copy_from_slice(&ffi::clock_ns(CLOCK_MONOTONIC).to_le_bytes());
    let id = (fnv1a_bytes(&buf) & SESSION_ID_MASK).max(1);
    if unbounded {
        id | SESSION_UNBOUNDED
    } else {
        id
    }
}

unsafe fn op_start_pm(slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    let slot = unsafe { &*slot };
    {
        let ctrl = unsafe { &mut *slot.ctrl.get() };
        if ctrl.pending_close {
            return 13;
        }
        if ctrl.running
            || ctrl.stopped
            || !profiler_valid_plan(ctrl.config.signature, ctrl.config.mask)
        {
            return 1;
        }
        // Safe: `!ctrl.running` verified above, so no `sample_worker` aliases `cfg` or `previous`.
        let (cfg, prev) = unsafe { (&mut *slot.cfg.get(), &mut *slot.previous.get()) };
        // DMA primes from its first packet. Only borrowed collectors need a baseline.
        if cfg.reader.owns_collector() {
            match checked_peaks(ctrl, cfg.device) {
                Ok([dram, _, generation]) => {
                    ctrl.peak_gen = generation;
                    ctrl.peak_dram_bps = dram;
                    ctrl.peaks_ok = true;
                }
                Err(-38) if !ctrl.peaks_ok => {}
                Err(rc) => return profiler_pm_status(rc),
            }
        } else {
            let rc = unsafe { take_snapshot(&cfg.reader, cfg.device, prev) };
            if rc != 0 {
                return profiler_pm_status(rc);
            }
            if prev.peak_warps == 0 && (ctrl.config.mask & !PM_BASIC_METRICS) != 0 {
                return 27;
            }
        }
        let cap = cfg.capacity as usize;
        let ring = ffi::mmap_anon(cap.wrapping_mul(size_of::<SampleCell>())).cast::<SampleCell>();
        if ring.is_null() {
            return 8;
        }
        let mut i = 0usize;
        while i < cap {
            let cell = unsafe { &*ring.add(i) };
            cell.sequence.store(0, Ordering::Relaxed);
            let mut j = 0usize;
            while j < SAMPLE_WORDS {
                if let Some(w) = cell.words.get(j) {
                    w.store(0, Ordering::Relaxed);
                }
                j += 1;
            }
            i += 1;
        }
        cfg.ring = ring;
        ctrl.consumed = 0;
        ctrl.peak_lts_sps = 0;
        ctrl.dma_stream = false;
        ctrl.dma_more = false;
        ctrl.dma_ov_empty = false;
        ctrl.dma_primed = false;
        ctrl.dma_overflow = false;
        ctrl.peak_pending = false;
        slot.published.store(0, Ordering::SeqCst);
        slot.quit.store(false, Ordering::SeqCst);
        slot.reprime.store(false, Ordering::SeqCst);
        slot.error.store(0, Ordering::SeqCst);
    }
    let start_rc = unsafe { start_continuous_backend(slot) };
    if start_rc != 0 {
        unsafe { release_ring(slot) };
        return start_rc;
    }
    let ctrl = unsafe { &mut *slot.ctrl.get() };
    ctrl.dma_terminal = false;
    ctrl.session = next_session_id(!ctrl.dma_stream);
    ctrl.running = true;
    0
}

unsafe fn op_stop_pm(slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    let slot = unsafe { &*slot };
    if !unsafe { (*slot.ctrl.get()).running } {
        return 1;
    }
    let rc = unsafe { stop_worker(slot, false, false) };
    if rc != 0 {
        return profiler_pm_status(rc);
    }
    let (dma_stream, peak_pending, confirmed) = unsafe {
        let ctrl = &*slot.ctrl.get();
        (
            ctrl.dma_stream,
            ctrl.peak_pending,
            has_confirmed_samples(slot, ctrl),
        )
    };
    // A fallback drain can make the entire ring wait for peak confirmation.
    let mut err = if dma_stream {
        if !peak_pending && !confirmed {
            let _ = unsafe { pull_dma_samples(slot, false) };
        }
        0
    } else {
        slot.error.load(Ordering::SeqCst)
    };
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &mut *slot.ctrl.get()) };
    if err == 0
        && profiler_stop_snapshot(
            cfg.reader.owns_collector(),
            dma_stream,
            slot.published.load(Ordering::SeqCst),
        )
        && !slot.reprime.load(Ordering::SeqCst)
    {
        // Stop is the last chance to sample. A busy read leaves no interval.
        let snap_rc = unsafe { collect_sample(slot, false) };
        if snap_rc != 0 && snap_rc != 13 {
            err = snap_rc;
        }
    }
    // Also retry a live batch whose peak was still pending when Stop began.
    if ctrl.peak_pending {
        refresh_lts_peak(ctrl, cfg.device);
    }
    err
}

unsafe fn op_disable_pm(slot: *const ProfilerSlot, _raw: *mut c_void) -> c_int {
    unsafe { disable_pm_slot(&*slot, false) }
}

fn image_peaks(device: u32) -> Result<[u64; 3], i32> {
    let mut peaks = [0; 3];
    let sym = ffi::load_rupti_sym(&SYM_PEAKS, c"rupti_pm_peaks");
    let Some(query) = (unsafe { fn_from_ptr::<PeaksFn>(sym) }) else {
        return Err(-38);
    };
    let rc = unsafe { query(device, &mut peaks) };
    // Reserve ENOSYS for a missing symbol, even if a provider returns it.
    if rc == -38 {
        return Err(-5);
    }
    if rc != 0 {
        return Err(rc);
    }
    if peaks[2] == 0 {
        return Err(-19);
    }
    Ok(peaks)
}

// An ordinal can be reopened on the same GPU while a batch awaits its peak.
fn refresh_lts_peak(ctrl: &mut CtrlState, device: u32) -> c_int {
    let [dram, lts, generation] = match image_peaks(device) {
        Ok(peaks) => peaks,
        Err(rc) => return profiler_pm_status(rc),
    };
    if generation != ctrl.peak_gen || dram != ctrl.peak_dram_bps {
        return 27;
    }
    ctrl.peak_lts_sps = ctrl.peak_lts_sps.max(lts);
    ctrl.peak_pending = false;
    0
}

fn decode_completion(
    ctrl: &CtrlState,
    skipped_drain: bool,
    end: u64,
    count: usize,
    capacity: usize,
) -> (bool, u32) {
    // An empty non-overflow read remains conclusive across peak retries only after Stop.
    let more_hw = (ctrl.dma_stream & !ctrl.dma_terminal)
        && (ctrl.dma_more || (!ctrl.stopped && skipped_drain));
    let done = ctrl.stopped && !more_hw && ctrl.consumed == end;
    let stop_reason = if count < capacity && more_hw {
        0 // CUPTI_PM_SAMPLING_DECODE_STOP_REASON_OTHER
    } else {
        profiler_decode_stop_reason(count, capacity)
    };
    (done, stop_reason)
}

fn has_confirmed_samples(slot: &ProfilerSlot, ctrl: &CtrlState) -> bool {
    !ctrl.peak_pending
        && (ctrl.dma_overflow || slot.published.load(Ordering::SeqCst) > ctrl.consumed)
}

unsafe fn op_decode(slot: *const ProfilerSlot, raw: *mut c_void) -> c_int {
    let (slot, params) = (unsafe { &*slot }, raw.cast::<PmSamplingDecodeData>());
    let (data, size, cfg_mask, running, stopped, ctrl_session, ctrl_dram, dma_stream, peak_pending) = unsafe {
        let ctrl = &*slot.ctrl.get();
        (
            addr_of!((*params).p_counter_data_image).read(),
            addr_of!((*params).counter_data_image_size).read(),
            ctrl.config.mask,
            ctrl.running,
            ctrl.stopped,
            ctrl.session,
            ctrl.peak_dram_bps,
            ctrl.dma_stream,
            ctrl.peak_pending,
        )
    };
    let Some((mut header, capacity, PM_HEADER_SIZE)) = (unsafe { image_info(data, size) }) else {
        return 1;
    };
    if header.plan.mask != cfg_mask {
        return 1;
    }
    if !running && !stopped {
        unsafe {
            addr_of_mut!((*params).overflow).write(0);
            addr_of_mut!((*params).decode_stop_reason)
                .write(profiler_decode_stop_reason(header.count as usize, capacity));
        }
        return 0;
    }
    if header.count > 0 && (header.session != ctrl_session || header.peak_dram_bps != ctrl_dram) {
        return 1;
    }
    let (ctrl_consumed, ctrl_overflow) = unsafe {
        let ctrl = &*slot.ctrl.get();
        (ctrl.consumed, ctrl.dma_overflow)
    };
    let buffered = (slot.published.load(Ordering::SeqCst) > ctrl_consumed) | ctrl_overflow;
    let skipped_drain = dma_stream & (peak_pending | buffered);
    if dma_stream && !skipped_drain {
        let pull_rc = unsafe { pull_dma_samples(slot, true) };
        // A later read can fail after a generation-bound round published intervals or overflow.
        if pull_rc != 0 && !has_confirmed_samples(slot, unsafe { &*slot.ctrl.get() }) {
            return pull_rc;
        }
    }
    let (cfg, ctrl) = unsafe { (&*slot.cfg.get(), &mut *slot.ctrl.get()) };
    // Leave drained samples and overflow pending until their LTS bound is available.
    if ctrl.peak_pending {
        let rc = refresh_lts_peak(ctrl, cfg.device);
        if rc != 0 {
            return rc;
        }
    }
    let end = slot.published.load(Ordering::SeqCst);
    let next = SampleRing {
        read: ctrl.consumed,
        overflow: ctrl.dma_overflow,
    }
    .catch_up(end, cfg.capacity);
    ctrl.dma_overflow = false;
    ctrl.consumed = next.read;
    let start_count = header.count;
    let mut ov = next.overflow;
    while ctrl.consumed < end && (header.count as usize) < capacity {
        let Some(off) = profiler_sample_offset(header.count as usize) else {
            break;
        };
        if !unsafe { copy_sample(slot, ctrl, data.add(off)) } {
            ov = true;
            break;
        }
        header.count += 1;
    }
    if header.count > start_count {
        header.session = ctrl.session;
        header.peak_dram_bps = ctrl.peak_dram_bps;
        header.peak_lts_sps = if start_count == 0 {
            ctrl.peak_lts_sps
        } else {
            header.peak_lts_sps.max(ctrl.peak_lts_sps)
        };
    }
    let (done, stop_reason) =
        decode_completion(ctrl, skipped_drain, end, header.count as usize, capacity);
    unsafe {
        data.cast::<ImageHeader>().write_unaligned(header);
        addr_of_mut!((*params).overflow).write(u8::from(ov));
        addr_of_mut!((*params).decode_stop_reason).write(stop_reason);
    }
    if done {
        unsafe { release_ring(slot) };
    }
    slot.error.load(Ordering::SeqCst)
}

// --- Slot claiming & shared entry gate ---

#[derive(Clone, Copy)]
enum ClaimKind {
    None,
    ReserveHost,
    Host,
    Sampler,
    Device,
}

fn claim_device(ordinal: usize) -> Result<*const ProfilerSlot, c_int> {
    let Some(slot) = PROFILERS.get(ordinal) else {
        return Err(1);
    };
    if slot.busy.swap(true, Ordering::AcqRel) {
        Err(12)
    } else {
        Ok(slot)
    }
}

fn claim_object(
    table: &'static [ProfilerSlot],
    object: *mut c_void,
) -> Result<*const ProfilerSlot, c_int> {
    if object.is_null() {
        return Err(19);
    }
    let mut i = 0usize;
    while i < table.len() {
        if let Some(slot) = table.get(i) {
            if slot.object.load(Ordering::Acquire) == object {
                if slot.busy.swap(true, Ordering::AcqRel) {
                    return Err(12);
                }
                if slot.object.load(Ordering::Acquire) != object {
                    slot.busy.store(false, Ordering::Release);
                    return Err(19);
                }
                return Ok(slot);
            }
        }
        i += 1;
    }
    Err(19)
}

fn reserve_host() -> Result<*const ProfilerSlot, c_int> {
    let mut i = 0usize;
    while i < PM_MAX_HOSTS {
        if let Some(slot) = HOSTS.get(i) {
            if slot.object.load(Ordering::Acquire).is_null()
                && !slot.busy.swap(true, Ordering::AcqRel)
            {
                if slot.object.load(Ordering::Acquire).is_null() {
                    return Ok(slot);
                }
                slot.busy.store(false, Ordering::Release);
            }
        }
        i += 1;
    }
    Err(12)
}

unsafe fn check_params_header(
    params: *const c_void,
    align: usize,
    full_size: usize,
    min_size: usize,
) -> bool {
    if ffi::in_fork_child() || !rupti::ring::valid_span(params as usize, align, full_size, 1) {
        return false;
    }
    let hdr = params.cast::<ParamHeader>();
    let (sz, priv_ptr) = unsafe {
        (
            addr_of!((*hdr).struct_size).read(),
            addr_of!((*hdr).p_priv).read(),
        )
    };
    sz >= min_size && priv_ptr.is_null()
}

unsafe fn run_entry(
    params: *mut c_void,
    align: usize,
    full_size: usize,
    min_size: usize,
    claim: ClaimKind,
    op: unsafe fn(*const ProfilerSlot, *mut c_void) -> c_int,
) -> c_int {
    // check_params_header rejects every profiler call in a fork child.
    if !unsafe { check_params_header(params, align, full_size, min_size) } {
        return 1;
    }
    if !ffi::begin() {
        return 12;
    }
    let _saved = SavedErrno::new();
    let claimed = match claim {
        ClaimKind::None => Ok(core::ptr::null()),
        ClaimKind::ReserveHost => reserve_host(),
        ClaimKind::Host => claim_object(&HOSTS, unsafe {
            params.cast::<u8>().add(16).cast::<*mut c_void>().read()
        }),
        ClaimKind::Sampler => claim_object(&PROFILERS, unsafe {
            params.cast::<u8>().add(16).cast::<*mut c_void>().read()
        }),
        ClaimKind::Device => {
            claim_device(unsafe { params.cast::<u8>().add(16).cast::<usize>().read() })
        }
    };
    let rc = match claimed {
        Ok(slot) => {
            let r = unsafe { op(slot, params) };
            if !slot.is_null() {
                unsafe { (*slot).busy.store(false, Ordering::Release) };
            }
            r
        }
        Err(err) => err,
    };
    unsafe { ffi::finish() };
    rc
}

macro_rules! profiler_entry {
    ($pub_name:ident, $rs:ident, $ty:ty, $min:expr, $claim:ident, $op:ident) => {
        #[no_mangle]
        unsafe extern "C" fn $rs(p: *mut $ty) -> c_int {
            const {
                assert!($min <= size_of::<$ty>());
                assert!(
                    $min >= 24 || matches!(ClaimKind::$claim, ClaimKind::None | ClaimKind::ReserveHost)
                );
            };
            crate::state::set_last_error(unsafe {
                run_entry(p.cast(), align_of::<$ty>(), size_of::<$ty>(), $min, ClaimKind::$claim, $op)
            })
        }
        export_cupti!($pub_name => $rs);
    };
}

profiler_entry!(
    cuptiProfilerInitialize,
    rs_pm_init,
    ParamHeader,
    16,
    None,
    op_initialize
);
profiler_entry!(
    cuptiProfilerDeInitialize,
    rs_pm_deinit,
    ParamHeader,
    16,
    None,
    op_deinitialize
);
profiler_entry!(
    cuptiProfilerHostInitialize,
    rs_host_init,
    ProfilerHostInitialize,
    48,
    ReserveHost,
    op_host_init
);
profiler_entry!(
    cuptiProfilerHostDeinitialize,
    rs_host_deinit,
    ObjParam,
    24,
    Host,
    op_host_release
);
profiler_entry!(
    cuptiProfilerHostConfigAddMetrics,
    rs_host_add,
    ProfilerHostConfigAddMetrics,
    40,
    Host,
    op_add_metrics
);
profiler_entry!(
    cuptiProfilerHostGetConfigImageSize,
    rs_host_cfgsz,
    ProfilerHostGetConfigImageSize,
    32,
    Host,
    op_config_size
);
profiler_entry!(
    cuptiProfilerHostGetConfigImage,
    rs_host_cfgimg,
    ProfilerHostGetConfigImage,
    40,
    Host,
    op_config_image
);
profiler_entry!(
    cuptiProfilerHostGetNumOfPasses,
    rs_host_passes,
    ProfilerHostGetNumOfPasses,
    40,
    None,
    op_passes
);
profiler_entry!(
    cuptiProfilerHostEvaluateToGpuValues,
    rs_host_eval,
    ProfilerHostEvaluateToGpuValues,
    72,
    Host,
    op_evaluate
);
profiler_entry!(
    cuptiPmSamplingGetCounterAvailability,
    rs_pm_avail,
    PmSamplingGetCounterAvailability,
    40,
    Device,
    op_availability
);
profiler_entry!(
    cuptiPmSamplingEnable,
    rs_pm_enable,
    PmSamplingEnable,
    32,
    Device,
    op_enable_pm
);
profiler_entry!(
    cuptiPmSamplingDisable,
    rs_pm_disable,
    ObjParam,
    24,
    Sampler,
    op_disable_pm
);
profiler_entry!(
    cuptiPmSamplingSetConfig,
    rs_pm_setcfg,
    PmSamplingSetConfig,
    60,
    Sampler,
    op_configure_pm
);
profiler_entry!(
    cuptiPmSamplingStart,
    rs_pm_start,
    ObjParam,
    24,
    Sampler,
    op_start_pm
);
profiler_entry!(
    cuptiPmSamplingStop,
    rs_pm_stop,
    ObjParam,
    24,
    Sampler,
    op_stop_pm
);
profiler_entry!(
    cuptiPmSamplingGetCounterDataSize,
    rs_pm_datasz,
    PmSamplingGetCounterDataSize,
    56,
    Sampler,
    op_data_size
);
profiler_entry!(
    cuptiPmSamplingCounterDataImageInitialize,
    rs_pm_cdi_init,
    PmSamplingCounterDataImageInitialize,
    40,
    Sampler,
    op_init_data
);
profiler_entry!(
    cuptiPmSamplingGetCounterDataInfo,
    rs_pm_info,
    PmSamplingGetCounterDataInfo,
    56,
    None,
    op_data_info
);
profiler_entry!(
    cuptiPmSamplingCounterDataGetSampleInfo,
    rs_pm_sinfo,
    PmSamplingCounterDataGetSampleInfo,
    64,
    Sampler,
    op_sample_info
);
profiler_entry!(
    cuptiPmSamplingDecodeData,
    rs_pm_decode,
    PmSamplingDecodeData,
    45,
    Sampler,
    op_decode
);

profiler_entry!(
    cuptiProfilerHostGetSupportedChips,
    rs_host_chips,
    ProfilerHostGetSupportedChips,
    32,
    None,
    op_chips
);
profiler_entry!(
    cuptiProfilerHostGetBaseMetrics,
    rs_host_base_metrics,
    ProfilerHostGetBaseMetrics,
    48,
    Host,
    op_base_metrics
);
profiler_entry!(
    cuptiProfilerHostGetSubMetrics,
    rs_host_sub_metrics,
    ProfilerHostGetSubMetrics,
    56,
    Host,
    op_sub_metrics
);
profiler_entry!(
    cuptiProfilerHostGetMetricProperties,
    rs_host_metric_properties,
    ProfilerHostGetMetricProperties,
    60,
    Host,
    op_metric_properties
);
profiler_entry!(
    cuptiProfilerHostGetMaxNumHardwareMetricsPerPass,
    rs_host_max_metrics,
    ProfilerHostGetMaxNumHardwareMetricsPerPass,
    48,
    None,
    op_max_metrics
);
profiler_entry!(
    cuptiProfilerHostGetRangeName,
    rs_host_range_name,
    ProfilerHostGetRangeName,
    56,
    None,
    op_range_name
);
