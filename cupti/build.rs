use std::{env, fs, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let major = if env::var_os("CARGO_FEATURE_CUDA12").is_some() { 12 } else { 13 };
    let host = env::var("HOST").unwrap();
    let target = env::var("TARGET").unwrap();
    let cc = if host != target && target.starts_with("aarch64") { "aarch64-linux-gnu-gcc" } else { "cc" };
    let root = Command::new(env::var("RUSTC").unwrap()).args(["--print", "sysroot"]).output().unwrap();
    let root = String::from_utf8(root.stdout).unwrap();
    generate(&out);
    let obj = out.join("shim.o");
    let map = out.join("exports.map");
    fs::write(&map,format!("libcupti.so.{major} {{ global: cupti*; cu[A-Z]*; local: *; }};\nlibcudart.so.{major} {{ global: cuda*; __cuda*; }};\n")).unwrap();
    assert!(Command::new(cc)
        .args([
            "-std=gnu11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fPIC",
            "-I../include",
            "-c",
            "src/shim.c",
            "-o"
        ])
        .arg(&obj)
        .arg(format!("-DPROFILE={major}"))
        .arg("-I")
        .arg(&out)
        .status()
        .unwrap()
        .success());
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=../include/rupti.h");
    for arg in [
        format!("-B{}/lib/rustlib/{host}/bin/gcc-ld", root.trim()),
        "-fuse-ld=lld".into(),
        obj.display().to_string(),
        format!("-Wl,--version-script={},-soname,libcupti.so.{major},-z,defs,-z,now,-z,relro", map.display()),
        "-ldl".into(),
        "-lc".into(),
    ] {
        println!("cargo:rustc-link-arg={arg}");
    }
}

fn generate(out: &std::path::Path) {
    let mut private = String::new();
    for name in [
        "rupti_ring_pop",
        "rupti_graph_release",
        "rupti_graph_poll",
        "rupti_graph_launch",
        "rupti_cuGraphInstantiate",
        "rupti_cuGraphExecDestroy",
        "stack_push",
        "stack_pop",
        "record_size",
        "emit_work",
        "emit_api",
        "gpu_begin",
        "gpu_end",
        "gpu_flush",
    ] {
        private.push_str(&format!("__asm__(\".hidden {name}\");\n"));
    }
    fs::write(out.join("private.h"), private).unwrap();
    let mut sites = String::from("static Site sites[]={\n");
    let mut wrappers = String::new();
    let mut hooks = String::from("static DriverHook hooks[]={\n");
    let definitions = fs::read_to_string("src/apis")
        .unwrap()
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .flat_map(|line| {
            let (numbers, rest) = line.split_once(' ').unwrap();
            let (name, cols) = rest.split_once(' ').unwrap();
            numbers.split(':').enumerate().map(move |(variant, id)| {
                let suffix = if variant == 0 { "" } else { "_ptsz" };
                format!("{id} {name}{suffix} {cols}")
            })
        })
        .collect::<Vec<_>>();
    for (index, line) in definitions.iter().enumerate() {
        let mut cols = line.split('|').map(str::trim);
        let (id, name) = cols.next().unwrap().split_once(' ').unwrap();
        let (domain, lib) =
            if name.trim_start_matches('_').starts_with("cuda") { (2, "RUNTIME") } else { (1, "DRIVER") };
        let cleanup = name.ends_with("GraphExecDestroy");
        let per_thread = name.ends_with("_ptsz");
        sites.push_str(&format!(
            "{{.domain={domain},.id={id},.cleanup={cleanup},.ptsz={per_thread},.name=\"{name}\"}},\n"
        ));
        let signature = cols.next().unwrap();
        let (args, packet, params, extra, forward) = if signature == "void" {
            (String::new(), String::new(), "NULL", String::new(), String::new())
        } else {
            let args = signature
                .split(',')
                .map(|p| p.rsplit([' ', '*']).next().unwrap())
                .collect::<Vec<_>>()
                .join(",");
            let fields = signature.replace(',', ";");
            let packet = format!("struct {{ {fields}; }} packet={{{args}}};");
            let forward = format!(",{args}");
            (args, packet, "&packet", format!(",{signature}"), forward)
        };
        let op = cols.next().filter(|s| !s.is_empty()).unwrap_or("(Op){0}");
        let direct = format!("real({args})");
        let invoke = cols.next().filter(|s| !s.is_empty()).unwrap_or(&direct);
        let post = cols.next().unwrap_or("");
        // Capture state and cached entry points can predate collection.
        let always = post.starts_with('!');
        let post = post.trim_start_matches('!');
        let nested = if post.starts_with("redirect(") {
            format!("int rc={direct}; {post} return rc;")
        } else {
            format!("return {direct};")
        };
        wrappers.push_str(&format!(
            r#"
typedef int (*Fn{index})({signature});
static __attribute__((noinline)) int active{index}(Fn{index} real,Q mask{extra}) {{
    int saved=errno;
    inside=true;
    {packet}
    Call call={{0}};
    Site *site=&sites[{index}];
    if(mask)enter(&call,site,mask,{op},{params});
    errno=saved;
    int rc={invoke};
    saved=errno;
    {post}
    if(mask)leave(&call,rc);
    inside=false;
    errno=saved;
    return rc;
}}
int {name}({signature}) {{
    Site *site=&sites[{index}];
    Fn{index} real=LOAD(site->bypass);
    if(__builtin_expect(real!=NULL,1))return {direct};
    real=NEXT({name},{lib});
    if(!real)return 3;
    Q mask=site->mask;
    if(!{always} && !mask){{
        site->bypass=real;
        if(site->mask)site->bypass=NULL;
        return {direct};
    }}
    if(inside){{{nested}}}
    return active{index}(real,mask{forward});
}}
"#
        ));
        if domain == 1 {
            let mut thunk = String::from("NULL");
            if name.starts_with("cuLaunch") {
                thunk = format!("dispatch{index}");
                wrappers.push_str(&format!(
                    r#"
static int {thunk}({signature}) {{
    Site *site=&sites[{index}];
    Fn{index} real=atomic_load_explicit(&site->dispatch,memory_order_acquire);
    Q mask=site->mask;
    if(!mask || inside)return {direct};
    return active{index}(real,mask{forward});
}}
"#
                ));
            }
            wrappers.push_str(&format!(
                "static __typeof__({name}) local{index} __attribute__((alias(\"{name}\")));\n"
            ));
            hooks.push_str(&format!("{{&sites[{index}],local{index},{thunk},NULL}},\n"));
        }
    }
    wrappers.push_str(&hooks);
    wrappers.push_str("{0}};\n");
    sites.push_str("{0}};\n");
    fs::write(out.join("sites.h"), sites).unwrap();
    fs::write(out.join("wrappers.h"), wrappers).unwrap();
}
