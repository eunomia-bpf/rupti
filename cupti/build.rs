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
        .args("-std=gnu11 -O3 -Wall -Wextra -Werror -fPIC -I../include -c src/shim.c -o".split_whitespace())
        .args([obj.display().to_string(), format!("-DPROFILE={major}"), format!("-I{}", out.display())])
        .status()
        .unwrap()
        .success());
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=../include/rupti.h");
    println!("cargo:rustc-link-arg=-B{}/lib/rustlib/{host}/bin/gcc-ld", root.trim());
    println!("cargo:rustc-link-arg=-fuse-ld=lld");
    println!("cargo:rustc-link-arg={}", obj.display());
    println!(
        "cargo:rustc-link-arg=-Wl,--version-script={},-soname,libcupti.so.{major},-z,defs,-z,now,-z,relro",
        map.display()
    );
    println!("cargo:rustc-link-lib=dl");
    println!("cargo:rustc-link-lib=c");
}
#[rustfmt::skip]
fn generate(out: &std::path::Path) {
    let private = "rupti_ring_pop rupti_graph_release rupti_graph_poll rupti_graph_launch rupti_graph_instantiate rupti_graph_destroy depth_after site_mask select_work stack_reset stack_push stack_pop reserve next_record record_size gpu_begin gpu_end gpu_flush emit_api emit_work uid graph_work route copy_detail"
        .split_whitespace()
        .map(|n| format!("__asm__(\".hidden {n}\");\n"))
        .collect::<String>();
    fs::write(out.join("private.h"), private).unwrap();
    let mut sites = String::from("static Site sites[]={\n");
    let mut wrappers = String::new();
    let mut hooks = String::from("static DriverHook hooks[]={\n");
    let mut index = 0;
    for line in include_str!("src/apis").lines().filter(|s|!s.starts_with('#')){
        let (ids,rest)=line.split_once(' ').unwrap();
        let (base,fields)=rest.split_once(' ').unwrap();
        for (id,suffix) in ids.split(':').zip(["","_ptsz"]) {
            let name=format!("{base}{suffix}");
            let mut cols=fields.split('|').skip(1).map(str::trim);
            let (domain,lib)=if base.trim_start_matches('_').starts_with("cuda"){(2,"RUNTIME")}else{(1,"DRIVER")};
            let cleanup = name.ends_with("GraphExecDestroy");
            let per_thread = name.ends_with("_ptsz");
            sites.push_str(&format!("{{.domain={domain},.id={id},.cleanup={cleanup},.ptsz={per_thread},.name=\"{name}\"}},\n"));
            let signature = cols.next().unwrap();
            let mut args=String::new(); let mut packet=String::new(); let mut extra=String::new(); let mut forward=String::new();
            let params=if signature=="void" {"NULL"} else {
                args=signature.split(',').map(|p|p.rsplit([' ','*']).next().unwrap()).collect::<Vec<_>>().join(",");
                let fields=signature.replace(',',";");
                packet=format!("struct {{ {fields}; }} packet={{{args}}};");
                extra=format!(",{signature}"); forward=format!(",{args}"); "&packet"
            };
            let op = cols.next().filter(|s| !s.is_empty()).unwrap_or("(Op){0}");
            let direct = format!("real({args})");
            let invoke = cols.next().filter(|s| !s.is_empty()).unwrap_or(&direct);
            let post = cols.next().unwrap_or("");
            // Capture state and cached entry points can predate collection.
            let always = post.starts_with('!');
            let post = post.trim_start_matches('!');
            let nested=if post.starts_with("redirect("){format!("int rc={direct}; {post} return rc;")}else{format!("return {direct};")};
            wrappers.push_str(&format!(r#"
typedef int (*Fn{index})({signature});
static __attribute__((noinline)) int active{index}(Fn{index} real,Q mask{extra}) {{
    int saved=errno; inside=true; {packet}
    Call call={{0}}; Site *site=&sites[{index}];
    if(mask) enter(&call,site,mask,{op},{params});
    errno=saved; int rc={invoke}; saved=errno; {post}
    if(mask) leave(&call,rc);
    inside=false; errno=saved; return rc;
}}
static __attribute__((noinline)) int slow{index}({signature}) {{
    Site *site=&sites[{index}]; Fn{index} real=NEXT({name},{lib});
    if(!real) return 3;
    Q mask=site->mask;
    if(!{always} && !mask) {{site->bypass=real; if(site->mask)site->bypass=NULL; return {direct};}}
    if(inside){{{nested}}}
    return active{index}(real,mask{forward});
}}
int {name}({signature}) {{
    Fn{index} real=LOAD(sites[{index}].bypass);
    return __builtin_expect(real!=NULL,1) ? {direct} : slow{index}({args});
}}
"#));
            if domain == 1 {
                let mut thunk = String::from("NULL");
                if name.starts_with("cuLaunch") {
                    thunk = format!("dispatch{index}");
                    wrappers.push_str(&format!(r#"
static int {thunk}({signature}) {{
    Site *site=&sites[{index}];
    Fn{index} real=atomic_load_explicit(&site->dispatch,memory_order_acquire);
    Q mask=site->mask;
    if(!mask || inside)return {direct};
    return active{index}(real,mask{forward});
}}
"#));
                }
                wrappers.push_str(&format!(
                    "static __typeof__({name}) local{index} __attribute__((alias(\"{name}\")));\n"
                ));
                hooks.push_str(&format!("{{&sites[{index}],local{index},{thunk},NULL}},\n"));
            }
            index += 1;
        }
    }
    wrappers.push_str(&hooks); wrappers.push_str("{0}};\n"); sites.push_str("{0}};\n");
    fs::write(out.join("sites.h"), sites).unwrap();
    fs::write(out.join("wrappers.h"), wrappers).unwrap();
}
