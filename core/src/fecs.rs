//! NVIDIA cl90cd.h, cl90cdtypes.h and cl90cdfecs.h (MIT). Keep oldest.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Header {
    pub get: u32,
    pub put: u32,
    pub count: u64,
    pub dropped: u64,
    pub var_dropped: u64,
}
pub fn next(get: u32, put: u32, n: u32) -> Option<u32> {
    if get >= n || put >= n || get == put {
        None
    } else if get == n - 1 {
        Some(0)
    } else {
        Some(get + 1)
    }
}
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Record {
    pub kind: u16,
    pub subtype: u16,
    pub var_data: u32,
    pub tag: u8,
    pub vm: u8,
    pub seq: u16,
    pub context: u32,
    pub pid_mig: u64,
    pub timestamp: u64,
}
pub fn identity(r: &Record) -> Option<(u64, u16)> {
    match r.kind {
        134 => Some((r.pid_mig, 0)),
        2 => Some((r.pid_mig & 0xffffffff, (r.pid_mig >> 48) as u16)),
        _ => None,
    }
}
pub fn decode(w: [u64; 4]) -> Option<Record> {
    let r = Record {
        kind: w[0] as u16,
        subtype: (w[0] >> 16) as u16,
        var_data: (w[0] >> 32) as u32,
        tag: w[1] as u8,
        vm: (w[1] >> 8) as u8,
        seq: (w[1] >> 16) as u16,
        context: (w[1] >> 32) as u32,
        pid_mig: w[2],
        timestamp: w[3],
    };
    if r.kind != 134 && r.kind != 2 {
        return None;
    }
    Some(r)
}
#[derive(Default, Clone, Copy)]
#[repr(C)]
pub struct State {
    pub active: u64,
    pub request: u64,
    pub save: u64,
    pub restore: u64,
    pub resets: u64,
    pub flags: u32,
}
fn elapsed(t: u64, start: u64, valid: u32) -> u64 {
    if valid != 0 && t >= start {
        t - start
    } else {
        0
    }
}
/// Return active duration and phase duration. One state per context and engine.
pub fn step(s: &mut State, tag: u8, t: u64) -> (u64, u64) {
    let mut run = 0;
    let mut phase = 0;
    match tag {
        4 => {
            s.restore = t;
            s.flags = 8;
        }
        5 | 6 => {
            phase = elapsed(t, s.restore, s.flags & 8);
            s.active = t;
            s.flags = 1;
        }
        1 => {
            s.request = t;
            s.flags |= 2;
        }
        2 | 10..=13 => {
            run = elapsed(t, s.active, s.flags & 1);
            phase = elapsed(t, s.request, s.flags & 2);
            s.save = t;
            s.flags = 4;
        }
        3 | 7 => {
            run = elapsed(t, s.active, s.flags & 1);
            phase = elapsed(t, s.save, s.flags & 4);
            s.flags = 0;
        }
        254 => {
            s.flags = 0;
            s.resets = s.resets.saturating_add(1);
        }
        _ => {}
    }
    (run, phase)
}
/// Snapshot before UPDATE_GET, which resets both drop counters.
#[allow(clippy::manual_map)]
pub fn acknowledge(h: &Header, n: u32) -> Option<(u32, u64, u64)> {
    if let Some(g) = next(h.get, h.put, n) {
        Some((g, h.dropped, h.var_dropped))
    } else {
        None
    }
}
/// Direct-mapped cache. A collision starts a fresh interval.
#[derive(Clone, Copy, Default)]
pub struct Context {
    pub pid: u64,
    pub vm: u8,
    pub mig: u16,
    pub id: u32,
    pub state: State,
}
#[allow(clippy::question_mark)]
pub fn track(table: &mut [Context], r: &Record, gap: bool) -> Option<(u64, u64)> {
    let Some((pid, mig)) = identity(r) else {
        return None;
    };
    if gap || r.tag == 254 {
        let mut i = 0;
        while i < table.len() {
            table[i].state.flags = 0;
            i += 1;
        }
    }
    if table.is_empty() {
        return None;
    }
    let c = &mut table[r.context as usize % table.len()];
    if c.pid != pid || c.vm != r.vm || c.mig != mig || c.id != r.context {
        *c = Context { pid, vm: r.vm, mig, id: r.context, state: State::default() };
    }
    Some(step(&mut c.state, r.tag, r.timestamp))
}
pub fn publish(rc: i32, record: &Record) -> bool {
    rc == 0 && identity(record).is_some()
}
