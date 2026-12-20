#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Free,
    Recording,
    Pending,
    Retired,
}
#[derive(Clone, Copy)]
pub struct Event {
    pub state: State,
    pub generation: u64,
    pub object: u64,
    pub time: u64,
    pub stream: u64,
    pub start: u64,
    pub end: u64,
}
impl Event {
    pub const EMPTY: Self = Self {
        state: State::Free,
        generation: 0,
        object: 0,
        time: 0,
        stream: 0,
        start: 0,
        end: 0,
    };
}
/// Handles are supplied from cold setup. Retired handles remain owned until cold
/// teardown; failed recording must never recycle an event still on a GPU stream.
pub struct Pool<const N: usize> {
    pub slots: [Event; N],
    tick: u64,
    pub dropped: u64,
}
impl<const N: usize> Pool<N> {
    pub const fn new() -> Self {
        Self {
            slots: [Event::EMPTY; N],
            tick: 0,
            dropped: 0,
        }
    }
    pub fn reserve(&mut self, stream: u64, every: u64, open: bool) -> Option<usize> {
        self.tick = self.tick.wrapping_add(1);
        if !open || every == 0 || self.tick % every != 0 {
            return None;
        }
        for (i, s) in self.slots.iter_mut().enumerate() {
            if s.state == State::Free && s.start != 0 && s.end != 0 {
                if s.generation >= (u64::MAX >> 8) {
                    s.state = State::Retired;
                    continue;
                }
                s.generation += 1;
                s.state = State::Recording;
                s.stream = stream;
                return Some(i);
            }
        }
        self.dropped = self.dropped.saturating_add(1);
        None
    }
    pub fn recorded(&mut self, i: usize, ok: bool) -> bool {
        if let Some(s) = self.slots.get_mut(i) {
            if s.state == State::Recording {
                s.state = if ok { State::Pending } else { State::Retired };
                return true;
            }
        }
        false
    }
    pub fn query(&mut self, i: usize, ready: bool, error: bool) -> bool {
        if let Some(s) = self.slots.get_mut(i) {
            if s.state == State::Pending {
                if error {
                    s.state = State::Retired;
                } else if ready {
                    s.state = State::Free;
                    return true;
                }
            }
        }
        false
    }
}
