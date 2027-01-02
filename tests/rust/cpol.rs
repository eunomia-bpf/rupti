// Read the CUDA 13.0 Update 1 realtime configuration emitted by tests/abi/cpol_sm0.c.
// This decoder is specific to these test configurations, outside the collector.
use rupti::pma::{
    pmm_metric_program_write_for, pmm_stream_unit, pmm_tpc_mux_write, pmm_unit_mux_write, sm_mux,
    variant, Variant,
};
use std::path::Path;

pub const CHIPS: [(&str, u32, u32); 7] = [
    ("ad102", 0x190, 2),
    ("ad103", 0x190, 3),
    ("gh100", 0x180, 0),
    ("gb100", 0x1a0, 0),
    ("gb110", 0x1a0, 3),
    ("gb202", 0x1b0, 2),
    ("gb20b", 0x1b0, 0xb),
];

struct Image(Vec<u8>);

impl Image {
    fn word(&self, p: usize) -> u32 {
        u32::from_le_bytes(self.0[p..p + 4].try_into().unwrap())
    }

    fn target(&self, p: usize) -> usize {
        p + self.word(p) as usize
    }

    // FlatBuffers tables may share a vtable on either side of the object.
    fn field(&self, table: usize, i: usize) -> Option<usize> {
        let half = |p| u16::from_le_bytes(self.0[p..p + 2].try_into().unwrap()) as usize;
        let v = table
            .checked_add_signed(-(self.word(table) as i32 as isize))
            .unwrap();
        let pos = 4 + 2 * i;
        (pos < half(v) && half(v + pos) != 0).then(|| table + half(v + pos))
    }

    fn item(&self, table: usize, field: usize, i: usize) -> usize {
        let vec = self.target(self.field(table, field).unwrap());
        assert!(i < self.word(vec) as usize);
        self.target(vec + 4 + i * 4)
    }

    fn signal(&self, table: usize) -> u32 {
        let payload = self.target(self.field(table, 1).unwrap());
        assert_eq!(self.word(payload), 4);
        self.word(payload + 4)
    }

    // The last record combines the masked fields of all raw dependencies.
    fn selector(&self, address: u32) -> (u32, u32) {
        let mux = self
            .0
            .windows(4)
            .rposition(|w| w == address.to_le_bytes())
            .unwrap();
        (self.word(mux + 4), self.word(mux + 12))
    }
}

pub fn check(dir: &Path) {
    let (mut words, mut selectors) = (0, 0);
    for (chip, arch, imp) in CHIPS {
        let v = variant(arch, imp).unwrap();
        let mut unicast = std::collections::BTreeSet::new();
        let (groups, limit) = match v {
            Variant::Hopper => (16, 9),
            Variant::Gb100 => (16, 10),
            Variant::Gb202 => (24, 8),
            _ => (32, 6),
        };
        for g in 0..groups {
            for t in 0..limit {
                let (addr, _, _) = pmm_tpc_mux_write(v, g, t, 0).unwrap();
                assert!(!matches!(addr, 0x424304 | 0x419b04));
                assert!(unicast.insert(addr), "{chip} {g} {t}");
                assert_eq!(pmm_tpc_mux_write(v, g, t, 1).unwrap().0, addr);
            }
        }
        for (group, slot, unit) in [
            ("cpol", 0, 0x19),
            ("inst", 1, 0x04),
            ("l1tex", 2, 0x19),
            ("tensor", 3, 0x04),
            ("dram", 9, 0x1e),
            ("lts", 10, 0x1b),
            ("pcie", 12, 0x0c),
        ] {
            if matches!(v, Variant::Gb20b) && matches!(slot, 9 | 12) {
                continue;
            }
            let image = Image(std::fs::read(dir.join(format!("{chip}.{group}"))).unwrap());
            if slot == 9 && !matches!(v, Variant::Gb202) {
                let sectors = std::fs::read(dir.join(format!("{chip}.sectors"))).unwrap();
                assert_eq!(sectors, image.0, "{chip} DRAM dependencies");
            }
            if slot == 10 {
                let split = Image(std::fs::read(dir.join(format!("{chip}.split"))).unwrap());
                assert_ne!(
                    bus_signals(&split),
                    bus_signals(&image),
                    "{chip} LTS operations"
                );
            }
            words += check_words(&image, chip, v, slot, unit);
            let muxes: &[u32] = match slot {
                9 => &[3],
                10 => match v {
                    Variant::Ada => &[2],
                    Variant::Gb20b => &[2, 3],
                    _ => &[2, 4],
                },
                12 => &[5],
                _ => {
                    check_selector(&image, v, slot);
                    selectors += 1;
                    continue;
                }
            };
            for &mux in muxes {
                let (offset, value, mask) = pmm_unit_mux_write(v, mux).unwrap();
                assert_eq!((value, mask), image.selector(offset), "{chip} {group}");
                selectors += 1;
            }
        }
        // Combo codes 6 ({slot 0, slot 3}) and 7 ({slot 2, slot 1})
        // compose disjoint SM_PM_CTRL bytes: each combo value, masked
        // by a single-profile CPOL image's selector mask, must equal
        // that image's selector value on every supported chip.
        let ctrl_addr = if matches!(v, Variant::Ada) {
            0x419b04
        } else {
            0x424304
        };
        let selector_of = |group: &str| {
            let image = Image(std::fs::read(dir.join(format!("{chip}.{group}"))).unwrap());
            image.selector(ctrl_addr)
        };
        let (v0, m0) = selector_of("cpol");
        let (v1, m1) = selector_of("inst");
        let (v2, m2) = selector_of("l1tex");
        let (v3, m3) = selector_of("tensor");
        let (_, c6, w6) = pmm_tpc_mux_write(v, 0, 0, 6).unwrap();
        let (_, c7, w7) = pmm_tpc_mux_write(v, 0, 0, 7).unwrap();
        assert_eq!(c6 & w6, c6, "{chip} combo 6 mask bounds");
        assert_eq!(c7 & w7, c7, "{chip} combo 7 mask bounds");
        assert_eq!(c6 & m0, v0, "{chip} combo 6 vs slot 0 selector");
        assert_eq!(c6 & m3, v3, "{chip} combo 6 vs slot 3 selector");
        assert_eq!(c7 & m2, v2, "{chip} combo 7 vs slot 2 selector");
        assert_eq!(c7 & m1, v1, "{chip} combo 7 vs slot 1 selector");
        assert_eq!(c6, sm_mux(v, 0) | sm_mux(v, 3));
        assert_eq!(c7, sm_mux(v, 2) | sm_mux(v, 1));
    }
    assert_eq!((words, selectors), (752, 52));
    println!(
        "API 130001: {words} programming words and {selectors} masked selectors on {} chips",
        CHIPS.len()
    );
}

fn bus_signals(image: &Image) -> [u32; 4] {
    let pass = image.item(image.target(0), 1, 0);
    let group = image.item(pass, 1, 0);
    let config = image.target(image.field(group, 2).unwrap());
    let table = image.item(config, 3, 0);
    assert_eq!(image.word(image.field(table, 0).unwrap()), 0x1b);
    std::array::from_fn(|i| image.signal(image.item(table, 1, i)))
}

fn check_words(image: &Image, chip: &str, v: Variant, slot: u32, unit: u32) -> usize {
    let (_, profile, tag) = pmm_stream_unit(v, 0, 0, slot).unwrap();
    assert_eq!(&image.0[4..8], b"LOPC");
    let root = image.target(0);
    let name = image.target(image.field(root, 3).unwrap());
    assert_eq!(
        &image.0[name + 4..name + 9],
        chip.to_ascii_uppercase().as_bytes()
    );
    let pass = image.item(root, 1, 0);
    let group = image.item(pass, 1, 0);
    let config = image.target(image.field(group, 2).unwrap());
    let table = image.item(config, 3, usize::from(unit == 0x19));
    assert_eq!(image.word(image.field(table, 0).unwrap()), unit);
    let mut words = [0; 16];
    for i in 0..4 {
        let aux = image.item(table, 2, i);
        let bus = image.item(table, 1, i);
        let control = image.item(table, 3, i);
        let byte = |k| image.field(control, k).map_or(0, |p| image.0[p] as u32);
        let mask = image.field(control, 3).map_or(0, |p| image.word(p));
        if mask != 0 {
            assert_eq!(byte(0), i as u32);
            words[4 + i] = byte(1) << 25 | byte(2) << 19 | mask;
        }
        words[i] = image.signal(aux);
        // Bus lanes 0,1,2,3 correspond to +50,+40,+48,+58.
        let index = 8 + 2 * [2, 0, 1, 3][i];
        words[index] = image.signal(bus);
        words[index + 1] = image.field(aux, 2).map_or(0, |p| image.word(p));
    }
    for (i, expected) in words.into_iter().enumerate() {
        let (off, actual) = pmm_metric_program_write_for(v, 0, profile, tag, i as u32 + 9).unwrap();
        assert_eq!(off, [0x00, 0x20, 0x40, 0x50][i / 4] + (i % 4) as u32 * 4);
        assert_eq!(
            actual.to_le_bytes(),
            expected.to_le_bytes(),
            "{chip} slot {slot} +{off:#x}"
        );
    }
    words.len()
}

fn check_selector(image: &Image, v: Variant, profile: u32) {
    let ada = matches!(v, Variant::Ada);
    let (value, mask) = image.selector(if ada { 0x419b04 } else { 0x424304 });
    let group = profile / 2;
    let (_, unicast, writable) = pmm_tpc_mux_write(v, 0, group, group).unwrap();
    let high = if matches!(v, Variant::Hopper | Variant::Gb100) {
        0x8000_0000
    } else {
        0
    };
    assert_eq!(
        mask,
        high | [0x8080ff, 0x80ff80, 0xff8080, 0x80ff80][profile as usize]
    );
    assert_eq!(writable & mask, mask);
    assert_eq!(unicast & mask, value);
    assert_eq!(sm_mux(v, profile), value);
}
