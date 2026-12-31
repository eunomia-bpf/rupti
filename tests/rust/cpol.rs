// Read the CUDA 13.0 Update 1 realtime configuration emitted by tests/abi/cpol_sm0.c.
// This decoder is specific to these test configurations, outside the collector.
use rupti::pma::{
    pmm_metric_program_write_for, pmm_stream_unit, pmm_tpc_mux_write, pmm_unit_mux_write, sm_mux,
    Variant,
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

pub fn check(dir: &Path, chip: &str, v: Variant) {
    let load = |group: &str| Image(std::fs::read(dir.join(format!("{chip}.{group}"))).unwrap());
    let image = load("cpol");
    check_words(&image, chip, v, 0, 0x19);
    check_selector(&image, v, 0);
    let tensor = load("tensor");
    check_selector(&tensor, v, 3);
    if matches!(v, Variant::Ada) {
        check_words(&tensor, chip, v, 3, 0x04);
        for (group, slot, unit, mux) in [
            ("inst", 1, 0x04, 0),
            ("l1tex", 2, 0x19, 0),
            ("dram", 9, 0x1e, 3),
            ("lts", 10, 0x1b, 2),
            ("pcie", 12, 0x0c, 5),
        ] {
            let image = load(group);
            check_words(&image, chip, v, slot, unit);
            if mux == 0 {
                check_selector(&image, v, slot);
            } else {
                let (offset, value, mask) = pmm_unit_mux_write(v, mux).unwrap();
                assert_eq!((value, mask), image.selector(offset), "{chip} {group}");
            }
        }
    }
}

fn check_words(image: &Image, chip: &str, v: Variant, slot: u32, unit: u32) {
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
}

fn check_selector(image: &Image, v: Variant, profile: u32) {
    let ada = matches!(v, Variant::Ada);
    let (value, mask) = image.selector(if ada { 0x419b04 } else { 0x424304 });
    let group = profile / 2;
    let (_, unicast, writable) = pmm_tpc_mux_write(v, 0, group, group).unwrap();
    assert_ne!(mask, 0);
    assert_eq!(writable & mask, mask);
    assert_eq!(unicast & mask, value);
    if ada {
        assert_eq!(
            mask,
            [0x8080ff, 0x80ff80, 0xff8080, 0x80ff80][profile as usize]
        );
        assert_eq!(sm_mux(v, profile), value);
    }
}
