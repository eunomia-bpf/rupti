use rupti::counter_ops::{DEVICE, SUB};

#[derive(Default)]
pub struct Handles {
    pub device: bool,
    pub subdevice: bool,
}

impl Handles {
    pub fn alloc(&mut self, object: u32) -> u32 {
        let live = match object {
            DEVICE => &mut self.device,
            SUB if self.device => &mut self.subdevice,
            _ => panic!("invalid RM object or missing parent"),
        };
        if *live {
            return 1;
        }
        *live = true;
        0
    }

    pub fn free(&mut self, client: u32, parent: u32, object: u32) {
        if object == DEVICE {
            assert_eq!(parent, client);
            assert!(self.device && !self.subdevice);
        } else {
            assert_eq!((parent, object), (0, client));
        }
        *self = Self::default();
    }
}
