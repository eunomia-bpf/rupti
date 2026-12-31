// Read the CUDA 13.0 Update 1 realtime configuration emitted by tests/abi/cpol_sm0.c.
// This decoder is specific to the SM_A test configuration, outside the collector.
use rupti::pma::{pmm_metric_program_write_for, pmm_tpc_mux_write, Variant};
use std::path::Path;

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
}

pub fn check(dir: &Path, chip: &str, v: Variant) {
    let image = Image(std::fs::read(dir.join(format!("{chip}.cpol"))).unwrap());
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
    let sm = image.item(config, 3, 1);
    assert_eq!(image.word(image.field(sm, 0).unwrap()), 0x19);
    let mut words = [0; 16];
    for i in 0..4 {
        let aux = image.item(sm, 2, i);
        let bus = image.item(sm, 1, i);
        let control = image.item(sm, 3, i);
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
        let (off, actual) = pmm_metric_program_write_for(v, 0, 0, 0x3f5, i as u32 + 9).unwrap();
        assert_eq!(
            actual.to_le_bytes(),
            expected.to_le_bytes(),
            "{chip} +{off:#x}"
        );
    }
    // Each image ends its mux records with the common masked selector.
    check_selector(&image, v, 0);
    let tensor = Image(std::fs::read(dir.join(format!("{chip}.tensor"))).unwrap());
    check_selector(&tensor, v, 1);
}

fn check_selector(image: &Image, v: Variant, group: u32) {
    let mux = image
        .0
        .windows(4)
        .rposition(|w| w == 0x424304u32.to_le_bytes())
        .unwrap();
    let mask = image.word(mux + 12);
    let (_, unicast, writable) = pmm_tpc_mux_write(v, 0, group, group).unwrap();
    assert_ne!(mask, 0);
    assert_eq!(writable & mask, mask);
    assert_eq!(unicast & mask, image.word(mux + 4));
}
