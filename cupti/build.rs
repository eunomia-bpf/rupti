use std::{env, fs, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let major = if env::var_os("CARGO_FEATURE_CUDA12").is_some() {
        12
    } else {
        13
    };
    let host = env::var("HOST").unwrap();
    let target = env::var("TARGET").unwrap();
    let cc = if host != target && target.starts_with("aarch64") {
        "aarch64-linux-gnu-gcc"
    } else {
        "cc"
    };
    let root = Command::new(env::var("RUSTC").unwrap())
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    let root = String::from_utf8(root.stdout).unwrap();
    generate(&out);
    let obj = out.join("shim.o");
    let map = out.join("exports.map");
    let glibc_old = if target.starts_with("aarch64") {
        "GLIBC_2.17"
    } else {
        "GLIBC_2.2.5"
    };
    let exports = format!(
        "libcupti.so.{major} {{ global: cupti*; cu[A-Z]*; nvtx*; InitializeInjection; InitializeInjectionNvtx2; local: *; }};\n\
         libcudart.so.{major} {{ global: cuda*; __cuda*; }};\n\
         {glibc_old} {{ global: dlsym; }};\n\
         GLIBC_2.34 {{ global: dlsym; }};\n"
    );
    fs::write(&map, exports).unwrap();
    assert!(Command::new(cc)
        .args(["-std=c11", "-O3", "-fPIC", "-I../include"])
        .args(["-Wall", "-Wextra", "-Wframe-larger-than=1536", "-Werror"])
        .args(["-c", "src/shim.c", "-o"])
        .args([
            obj.display().to_string(),
            format!("-DPROFILE={major}"),
            format!("-I{}", out.display())
        ])
        .status()
        .unwrap()
        .success());
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=../include/rupti.h");
    println!(
        "cargo:rustc-link-arg=-B{}/lib/rustlib/{host}/bin/gcc-ld",
        root.trim()
    );
    println!("cargo:rustc-link-arg=-fuse-ld=lld");
    println!("cargo:rustc-link-arg={}", obj.display());
    println!(
        "cargo:rustc-link-arg=-Wl,--version-script={},-soname,libcupti.so.{major},\
         -z,defs,-z,now,-z,relro",
        map.display()
    );
    println!("cargo:rustc-link-lib=dl");
    println!("cargo:rustc-link-lib=c");
}

fn generate(out: &std::path::Path) {
    let private = "rupti_graph_release rupti_graph_poll rupti_graph_launch rupti_graph_instantiate rupti_graph_destroy \
        depth_after site_mask select_work stack_reset stack_push stack_pop reserve next_record \
        configure_limits gpu_anchor record_size gpu_begin gpu_end gpu_flush gpu_break_chain emit_api \
        emit_work next_handle lookup_handle buffer_bound profiler_cleanup copy_detail copy_detail_mem \
        runtime_memcpy_dir sm_shared_memory_executed sanitize_shared_memory_config \
        kernel_shmem_limit_config kernel_local_memory_total user_gate fork_gen gate_operand fork_event \
        callback_open hw_normalize_cbid buffer_probe_count buffer_probe_slot sync_mem_op_kind \
        alloc_extent_bytes channel_elem_bytes rust_eh_personality cbid_static_name scope_is_scoped \
        scope_domain_bits scope_domain_update scoped_mask report_callback reset_scopes resource graph_notice \
        dependencies created_node cloned stream_event_rs flush_overhead reset_allocations \
        allocation_event_rs peer_copy_fill reset_markers nvtx_advance_start_epoch nvtx_shutdown \
        shim_in_fork_child shim_foreign_pid shim_uid shim_handle_hash shim_timestamp shim_gettid \
        shim_owner_pid shim_tls_pid shim_refresh shim_callback_enter shim_callback_leave shim_dispatch_cb \
        shim_ctx_default_stream_id shim_context_device shim_query_current_device shim_clear_cached_ctx \
        shim_remember_context shim_inside_or_resolve shim_begin shim_finish shim_load_driver_sym shim_lost \
        shim_lost_pool shim_remember_stream_prio shim_current_mask shim_generation shim_resolve_nvtx \
        shim_nvtx_tls shim_load_rupti_sym shim_next_serial shim_qmd_kernel_info shim_qmd_next_corr_id \
        shim_dyn_current_context shim_dyn_capturing shim_dyn_clock_fn shim_dyn_count_drops \
        shim_dyn_lost_graph shim_dyn_kernel_name shim_ticks_per_ns shim_tls_device shim_lost_etbl \
        graph_configure graph_has_live poll_graphs retire_modules context_gone graph_instantiate \
        graph_instantiate_flags graph_instantiate_params graph_replay graph_destroy_exec etbl_set_api_bit \
        etbl_set_api_all etbl_set_cb_bit etbl_set_cb_all etbl_reset_bits etbl_cached_cb_name etbl_active \
        etbl_in_internal_cb etbl_set_in_alloc etbl_in_hw_cb etbl_tls_depth etbl_tls_corr_id \
        etbl_tls_reset_epoch etbl_tls_reset_qmd_cache etbl_is_default_stream etbl_stream_capturing \
        etbl_drain etbl_recalibrate_all etbl_retire_ctx etbl_fast_mask etbl_on_callback etbl_ensure_init \
        etbl_sync_domains etbl_finalize etbl_unsubscribe_driver shim_etbl_tls_page shim_users_exiting \
        shim_kinds shim_capture_depth shim_capture_change shim_subscriber_ptr shim_invoke_subscriber \
        shim_can_call shim_ensure_tid_pid shim_lookup_stream_prio shim_refresh_ctx_cache_cfg \
        shim_get_dev_props shim_lane_ptr shim_event_seq_store shim_event_seq_load \
        shim_ext_stack_reset_and_get shim_dispatch_transfer_detail shim_dispatch_shared_bytes \
        shim_dispatch_launch_dims shim_resolve_rt_memcpy_detail shim_stamp_metadata \
        shim_collect_metadata_bits shim_etbl_dispatch_fn shim_detach_driver shim_debug_log_backend"
        .split_whitespace()
        .map(|n| format!("__asm__(\".hidden {n}\");\n"))
        .collect::<String>();
    fs::write(out.join("private.h"), private).unwrap();
    let (mut sites, mut wrappers, mut hooks) = (
        String::from("static Site sites[]={\n"),
        String::new(),
        String::from("static DriverHook hooks[]={\n"),
    );
    let mut index = 0;
    for line in include_str!("src/apis")
        .lines()
        .filter(|s| !s.starts_with('#'))
    {
        let (ids, rest) = line.split_once(' ').unwrap();
        let (base, fields) = rest.split_once(' ').unwrap();
        let thread_suffix = if fields.contains("sync_transfer(") {
            "_ptds"
        } else {
            "_ptsz"
        };
        for (id, suffix) in ids.split(':').zip(["", thread_suffix]) {
            let name = format!("{base}{suffix}");
            let mut cols = fields.split('|').skip(1).map(str::trim);
            let (domain, lib) = if base.trim_start_matches('_').starts_with("cuda") {
                (2, "RUNTIME")
            } else {
                (1, "DRIVER")
            };
            let (cleanup, per_thread) = (
                base.ends_with("GraphExecDestroy")
                    || base.ends_with("GraphLaunch")
                    || base.starts_with("cuCtxDestroy")
                    || base.contains("PrimaryCtxReset")
                    || base == "cudaDeviceReset",
                !suffix.is_empty(),
            );
            sites.push_str(&format!(
                "{{.domain={domain},.id={id},.cleanup={cleanup},\
                 .ptsz={per_thread},.name=\"{name}\"}},\n"
            ));
            let signature = cols.next().unwrap();
            let mut args = String::new();
            let mut packet = String::new();
            let mut extra = String::new();
            let mut forward = String::new();
            let params = if signature == "void" {
                "NULL"
            } else {
                args = signature
                    .split(',')
                    .map(|p| p.rsplit([' ', '*']).next().unwrap())
                    .collect::<Vec<_>>()
                    .join(",");
                let fields = signature.replace(',', ";");
                packet = format!("struct {{ {fields}; }} packet={{{args}}};");
                extra = format!(",{signature}");
                forward = format!(",{args}");
                "&packet"
            };
            let op = cols
                .next()
                .filter(|s| !s.is_empty())
                .unwrap_or("(Operation){0}");
            let changes = base.starts_with("cuCtx") && !base.starts_with("cuCtxSynchronize")
                || base.starts_with("cuDevicePrimaryCtxReset")
                || matches!(base, "cudaSetDevice" | "cudaDeviceReset");
            wrappers.push_str(&format!("typedef int (*Fn{index})({signature});\n"));
            let direct = if changes {
                wrappers.push_str(&format!(
                    r#"static int forward{index}(Fn{index} real{extra}) {{
    int status = real({args});
    cached_ctx = NULL;
    return status;
}}
"#
                ));
                format!("forward{index}(real{forward})")
            } else {
                format!("real({args})")
            };
            let invoke = cols.next().filter(|s| !s.is_empty()).unwrap_or(&direct);
            let post = cols.next().unwrap_or("");
            let (always, post) = (post.starts_with('!'), post.trim_start_matches('!'));
            wrappers.push_str(&format!(
                r#"static __attribute__((noinline)) int active{index}(Fn{index} real,
    uint64_t mask{extra}) {{
    int saved = errno;
    Call call = {{0}};
    Site *site = &sites[{index}];
    {packet}
    if (mask) enter(&call, site, mask, {op}, {params});
    errno = saved;
    int rc = {invoke};
    saved = errno;
    {post}
    if (mask) leave(&call, rc);
    finish();
    errno = saved;
    return rc;
}}

static __attribute__((noinline)) int slow{index}({signature}) {{
    Site *site = &sites[{index}];
    Fn{index} real = LOAD(site->target);
    if (!real) real = resolve(&site->target, "{name}", {lib});
    uint64_t mask = site->mask;
    if (!real) return 3;
    if (etbl_active() && !mask) {{
        return {direct};
    }}
    if (!{always} && !mask) {{
        site->bypass = real;
        if (site->mask) site->bypass = NULL;
        return {direct};
    }}
    return begin() ? active{index}(real, mask{forward}) : {direct};
}}

int {name}({signature}) {{
    Fn{index} real = LOAD(sites[{index}].bypass);
    return __builtin_expect(real != NULL, 1) ? {direct} : slow{index}({args});
}}
"#
            ));
            if domain == 1 {
                let mut thunk = String::from("NULL");
                if name.starts_with("cuLaunch") {
                    thunk = format!("dispatch{index}");
                    wrappers.push_str(&format!(
                        r#"static int {thunk}({signature}) {{
    Site *site = &sites[{index}];
    Fn{index} real = atomic_load_explicit(&site->dispatch, memory_order_acquire);
    uint64_t mask = site->mask;
    return mask && begin() ? active{index}(real, mask{forward}) : {direct};
}}"#
                    ));
                }
                wrappers.push_str(&format!(
                    "static int local{index}({signature}) __attribute__((alias(\"{name}\")));\n"
                ));
                hooks.push_str(&format!("{{&sites[{index}],local{index},{thunk}}},\n"));
            }
            index += 1;
        }
    }
    wrappers.push_str(&hooks);
    wrappers.push_str("{0}};\n");
    sites.push_str("{0}};\n");
    fs::write(out.join("sites.h"), sites).unwrap();
    fs::write(out.join("wrappers.h"), wrappers).unwrap();
}
