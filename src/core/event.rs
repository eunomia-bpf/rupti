#![forbid(unsafe_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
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
impl Event {
    pub fn accepts(&self, generation: u64) -> bool {
        matches!(self.state, State::Recording) && self.generation == generation
    }
    pub fn acquire(&mut self, stream: u64) -> bool {
        if !matches!(self.state, State::Free) || self.start == 0 || self.end == 0 {
            return false;
        }
        if self.generation >= 72057594037927935 {
            self.state = State::Retired;
            return false;
        }
        self.generation += 1;
        self.state = State::Recording;
        self.stream = stream;
        true
    }
    pub fn finish(&mut self, ok: bool) -> bool {
        if !matches!(self.state, State::Recording) {
            return false;
        }
        self.state = if ok { State::Pending } else { State::Retired };
        true
    }
    pub fn harvest(&mut self, ready: bool, error: bool) -> bool {
        if !matches!(self.state, State::Pending) {
            return false;
        }
        if error {
            self.state = State::Retired;
            return false;
        }
        if ready {
            self.state = State::Free;
        }
        ready
    }
    pub fn reset(&mut self) {
        *self = Self {
            generation: self.generation,
            ..Self::EMPTY
        };
    }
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
    #[allow(clippy::manual_is_multiple_of)]
    pub fn reserve(&mut self, stream: u64, every: u64, open: bool) -> Option<usize> {
        self.tick = self.tick.wrapping_add(1);
        if !open || every == 0 || self.tick % every != 0 {
            return None;
        }

        let mut i = 0;
        while i < N && !self.slots[i].acquire(stream) {
            i += 1;
        }
        if i < N {
            Some(i)
        } else {
            self.dropped = self.dropped.saturating_add(1);
            None
        }
    }
    pub fn recorded(&mut self, i: usize, ok: bool) -> bool {
        i < N && self.slots[i].finish(ok)
    }
    pub fn query(&mut self, i: usize, ready: bool, error: bool) -> bool {
        i < N && self.slots[i].harvest(ready, error)
    }
}
impl<const N: usize> Default for Pool<N> {
    fn default() -> Self {
        Self::new()
    }
}
