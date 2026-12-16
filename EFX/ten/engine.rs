//! Searcher. The saved menus and arithmetic conflicts are checked separately.
//! rustc --edition=2021 --cfg engine --crate-type cdylib -C overflow-checks=yes -O engine.rs
mod exact;
include!("oracle.rs");
include!("terminal.rs");
use exact::{Rel, Simplex};
use std::collections::HashSet;
use std::ffi::{c_char, CStr};

const D: usize = 59049;
const MID: usize = D / 2;

fn code(a: B) -> String {
    let mut bytes = [b'4'; 10];
    for (i, m) in a.iter().enumerate() {
        for g in bits(*m) {
            bytes[g.trailing_zeros() as usize] = b'0' + i as u8;
        }
    }
    String::from_utf8(bytes.to_vec()).unwrap()
}
pub struct Engine {
    core: Option<Core>,
    precedes: [[i32; 4]; 4],
    urgency: [usize; 4],
    prefix: Vec<Vec<usize>>,
    rank: [Rank; 4],
    basis: [Vec<Rel>; 4],
    list: Vec<Alloc>,
    p3: [usize; M],
    table: Vec<i32>,
    cols: Vec<(usize, Rel)>,
    clauses: Vec<i32>,
    failures: Vec<Vec<i32>>,
    menu: Vec<B>,
    floors: Vec<usize>,
    used: HashSet<B>,
    conflicts: Vec<(usize, Vec<(i64, Rel)>)>,
    processed: usize,
    flags: i32,
    batch: usize,
    steps: usize,
    model: [[i64; 10]; 4],
    pivots: usize,
}
impl Engine {
    fn new(text: &str, policy: usize, flags: i32, batch: usize) -> Self {
        let core = text.starts_with('T').then(|| Core::new(text, policy));
        if core.is_some() {
            assert_eq!(flags & 64, 0)
        }
        let p: Vec<_> = if core.is_some() {
            vec![""; 4]
        } else {
            text.split(',').collect()
        };
        let prefix: Vec<Vec<_>> = p
            .iter()
            .map(|s| s.bytes().map(|b| (b - b'0') as usize).collect())
            .collect();
        let mut rank: [Rank; 4] = std::array::from_fn(|i| Rank::new(p[i]));
        if flags & 64 != 0 {
            let union = rank.iter().fold(0, |m, r| m | r.prefix);
            rank[((flags >> 7) & 3) as usize].setup(1023 - union);
        }
        let list = if batch > 0 && core.is_none() {
            prepare(&rank, policy)
        } else {
            Vec::new()
        };
        let mut p3 = [0; M];
        for g in 0..10 {
            p3[1 << g] = 3usize.pow(g)
        }
        for a in 1..M {
            let l = a & (a - 1);
            p3[a] = p3[l] + p3[a - l];
        }
        let basis = std::array::from_fn(|i| {
            let mut rows: Vec<_> = (0..10).map(Rel::unit).collect();
            for (k, &g) in prefix[i].iter().enumerate() {
                let b = if k + 1 < prefix[i].len() {
                    1 << prefix[i][k + 1]
                } else {
                    1023 - rank[i].prefix
                };
                for h in bits(b) {
                    rows.push(Rel {
                        plus: 1 << g,
                        minus: h,
                        key: 0,
                    })
                }
            }
            rows
        });
        let mut eng = Self {
            core,
            precedes: [[-1; 4]; 4],
            urgency: [0, 1, 2, 3],
            prefix,
            rank,
            basis,
            list,
            p3,
            table: vec![0; D * 4],
            cols: vec![(0, Rel::unit(0)); 2],
            clauses: vec![1, 0],
            failures: Vec::new(),
            menu: Vec::new(),
            floors: Vec::new(),
            used: HashSet::new(),
            conflicts: Vec::new(),
            processed: 2,
            flags,
            batch,
            steps: 0,
            model: [[0; 10]; 4],
            pivots: 0,
        };
        if let Some(c) = core {
            eng.fixed(c);
            if c.rule == 7 {
                eng.priority(c);
            }
            eng.old_facts(c);
            if flags & 8192 != 0 {
                // Also make the LP separation honor graph and priority clauses.
                // Boolean priority clauses are discharged before choosing the
                // comparison that witnesses each remaining disjunction.
                let graph = eng
                    .clauses
                    .split(|&t| t == 0)
                    .filter(|cl| !cl.is_empty() && !cl.contains(&1))
                    .map(|cl| cl.to_vec())
                    .collect::<HashSet<_>>();
                let mut graph = graph.into_iter().collect::<Vec<_>>();
                graph.sort();
                eng.failures.extend(graph);
            }
        }
        if flags & 1 != 0 {
            for i in 0..4 {
                for g in 0..10 {
                    for h in 0..g {
                        eng.lit(i, 1 << g, 1 << h);
                    }
                }
            }
        }
        if flags & 64 != 0 {
            // The goods outside every displayed prefix have identical roles.
            // Sort them according to a single designated agent.
            let pivot = ((flags >> 7) & 3) as usize;
            let union = eng.rank.iter().fold(0, |m, r| m | r.prefix);
            for x in bits(1023 - union) {
                for y in bits(1023 - union).filter(|&y| x < y) {
                    let l = eng.lit(pivot, x, y);
                    eng.add(&[l]);
                    eng.basis[pivot].push(Rel {
                        plus: x,
                        minus: y,
                        key: 0,
                    });
                }
            }
        }
        eng
    }
    #[inline]
    fn idx(&self, i: usize, a: usize, b: usize) -> usize {
        i * D + MID + self.p3[a] - self.p3[b]
    }
    // Try to fix a comparison using only unconditional relations. Save
    // its positive dependence so extraction never needs to trust the LP.
    fn impossible(&mut self, i: usize, a: usize, b: usize) -> bool {
        let mut rows = self.basis[i].clone();
        rows.push(Rel {
            plus: a,
            minus: b,
            key: 0,
        });
        if let Some(cert) = Simplex::new().solve(&rows) {
            self.conflicts.push((i, cert));
            true
        } else {
            false
        }
    }
    fn lit(&mut self, i: usize, a: usize, b: usize) -> i32 {
        let id = self.idx(i, a, b);
        let val = self.table[id];
        if val != 0 {
            return val;
        }
        let (a, b) = (a & !b, b & !a);
        assert_ne!(a, b);
        let t = if self.rank[i].dominates(a, b) {
            1
        } else if self.rank[i].dominates(b, a) {
            -1
        } else if self.flags & 16384 != 0 && self.impossible(i, a, b) {
            -1
        } else if self.flags & 16384 != 0 && self.impossible(i, b, a) {
            1
        } else {
            let key = self.cols.len() as i32;
            self.cols.push((
                i,
                Rel {
                    plus: a,
                    minus: b,
                    key,
                },
            ));
            key
        };
        let op = self.idx(i, b, a);
        self.table[id] = t;
        self.table[op] = -t;
        t
    }
    #[inline]
    fn add(&mut self, c: &[i32]) {
        if c.contains(&1) || c.contains(&0) {
            return;
        }
        for &x in c {
            if x != -1 {
                self.clauses.push(x)
            }
        }
        self.clauses.push(0);
    }
    fn mono(&mut self, i: usize, r: Rel) {
        let (a, b, w) = (r.plus, r.minus, r.key);
        for y in bits(b) {
            let l = self.lit(i, a, b - y);
            self.add(&[-w, l]);
            for x in bits(a) {
                if a == x && b == y {
                    continue;
                }
                let m = self.lit(i, x, y);
                let n = self.lit(i, a - x, b - y);
                self.add(&[-w, m, n]);
            }
            if self.flags & 2 != 0 {
                for u in bits(1023 - a - b) {
                    let n = self.table[self.idx(i, a, b - y + u)];
                    if n.abs() < 2 || n.abs() >= w.abs() {
                        continue;
                    }
                    let m = self.lit(i, u, y);
                    self.add(&[-w, m, n]);
                    self.add(&[w, -m, -n]);
                }
            }
        }
        if self.flags & 4 != 0 && a.count_ones() + b.count_ones() >= 4 {
            let mut a1 = a;
            while a1 != 0 {
                let mut b1 = b;
                while b1 != 0 {
                    if (a1 != a || b1 != b) && a1.leading_zeros() == a.leading_zeros() {
                        let l = self.lit(i, a1, b1);
                        let m = self.lit(i, a - a1, b - b1);
                        self.add(&[-w, l, m]);
                    }
                    b1 = (b1 - 1) & b;
                }
                a1 = (a1 - 1) & a;
            }
        }
    }
    fn theory(&mut self) {
        if self.flags & 1 == 0 {
            return;
        }
        while self.processed < self.cols.len() {
            let (i, r) = self.cols[self.processed];
            self.processed += 1;
            self.mono(i, r);
            self.mono(i, r.flip())
        }
    }
    fn block(&mut self, a: B) {
        self.block_as(a, None)
    }
    fn block_as(&mut self, a: B, given: Option<usize>) {
        assert!(self.used.insert(a));
        let mut terms = Vec::with_capacity(16);
        let mut compare = a;
        let mut floors = 0;
        if let Some(c) = self.core {
            for i in 0..4 {
                let mut insist = c.rule != 7 && c.score(a).is_some_and(|j| c.require(i, j, a));
                if let Some(p) = given {
                    if p & (1 << i) != 0 {
                        assert_ne!(a[i], c.base[i]);
                        insist = true;
                        floors |= 1 << i;
                        compare[i] = c.base[i];
                    }
                } else if self.flags & 4096 != 0 && a[i] != c.base[i] {
                    let value = |b: usize| {
                        bits(b)
                            .map(|x| self.model[i][x.trailing_zeros() as usize])
                            .sum::<i64>()
                    };
                    let floor = value(c.base[i]);
                    if value(a[i]) > floor
                        && (0..4).all(|j| i == j || bits(a[j]).all(|h| value(a[j] - h) <= floor))
                    {
                        insist = true;
                        floors |= 1 << i;
                        compare[i] = c.base[i];
                    }
                }
                if insist {
                    terms.push(self.lit(i, c.base[i], a[i]));
                }
            }
        }
        self.floors.push(floors);
        for i in 0..4 {
            let mut raw = Vec::with_capacity(10);
            let r = &self.rank[i];
            for &b in &a {
                if b == a[i] || b.is_power_of_two() {
                    continue;
                }
                let mut low = b & !r.prefix;
                if low == 0 {
                    low = bits(b)
                        .max_by_key(|g| r.rank[g.trailing_zeros() as usize])
                        .unwrap()
                }
                for g in bits(low) {
                    if !r.dominates(compare[i], b - g) {
                        raw.push(b - g)
                    }
                }
            }
            for &t in &raw {
                if raw
                    .iter()
                    .any(|&u| t & u == 0 && self.rank[i].dominates(u, t))
                {
                    continue;
                }
                if t == compare[i] {
                    continue;
                }
                let l = self.lit(i, t, compare[i]);
                terms.push(l);
            }
        }
        if let Some(c) = self.core.filter(|c| c.rule == 7 && c.score(a).is_some()) {
            for i in 0..4 {
                if a[i] == c.base[i] {
                    continue;
                }
                let mut cl = terms.clone();
                cl.push(self.lit(i, c.base[i], a[i]));
                for j in 0..4 {
                    if i != j && a[j] != c.base[j] {
                        cl.push(self.precedes[j][i]);
                    }
                }
                self.add(&cl);
                self.failures.push(cl);
            }
        } else {
            self.add(&terms);
            self.failures.push(terms);
        }
        self.menu.push(a);
    }
    fn select(&mut self, need: usize) -> usize {
        let mut val = [[0i64; 1024]; 4];
        let mut trim = val;
        for i in 0..4 {
            for s in 1usize..M {
                let g = s.trailing_zeros() as usize;
                let prev = s & (s - 1);
                val[i][s] = val[i][prev] + self.model[i][g];
                trim[i][s] = if prev == 0 {
                    0
                } else {
                    val[i][prev].max(trim[i][prev] + self.model[i][g])
                };
            }
        }
        if let Some(c) = self.core {
            let n = self.lex_search(need, &val, &trim, c);
            self.theory();
            return n;
        }
        let mut got = 0;
        for k in 0..self.list.len() {
            let a = self.list[k].a.map(|b| b as usize);
            if (0..4).all(|i| (0..4).all(|j| val[i][a[i]] >= trim[i][a[j]]))
                && !self.used.contains(&a)
            {
                self.block(a);
                got += 1;
                if got >= need {
                    break;
                }
            }
        }
        self.theory();
        got
    }
    fn refine(&mut self, truth: &[i32], max_conf: usize) -> i32 {
        self.steps += 1;
        let has_priority = self.core.is_some_and(|c| c.rule == 7);
        if has_priority {
            for i in 0..4 {
                self.urgency[i] = (0..4)
                    .filter(|&j| {
                        i != j && {
                            let x = self.precedes[j][i];
                            truth[x.unsigned_abs() as usize] == x
                        }
                    })
                    .count();
            }
        }
        let mut seen = vec![false; self.cols.len()];
        let mut need: [Vec<Rel>; 4] = std::array::from_fn(|_| Vec::new());
        let mut counts = vec![0u32; self.cols.len()];
        for clause in &self.failures {
            for &x in clause {
                if truth[x.unsigned_abs() as usize] == x {
                    counts[x.unsigned_abs() as usize] += 1;
                }
            }
        }
        for clause in &self.failures {
            let mut best = 0;
            if has_priority
                && clause
                    .iter()
                    .any(|&x| (2..8).contains(&x.abs()) && truth[x.unsigned_abs() as usize] == x)
            {
                continue;
            }
            for &x in clause {
                let k = x.unsigned_abs() as usize;
                if truth[k] == x {
                    if seen[k] {
                        best = k;
                        break;
                    }
                    if counts[k] > counts[best] {
                        best = k
                    }
                }
            }
            assert_ne!(best, 0);
            if seen[best] {
                continue;
            }
            seen[best] = true;
            let (i, w) = self.cols[best];
            let w = if truth[best] > 0 { w } else { w.flip() };
            need[i].push(w)
        }
        let before = self.conflicts.len();
        let mut complete = true;
        for i in 0..4 {
            if self.flags & 1024 != 0 {
                // Active two-term sums.  Learn only when this particular
                // SAT assignment violates the resulting three-term cut.
                let q = &need[i];
                let mut n = 0;
                'terms: for (at, &r) in q.iter().enumerate() {
                    for &w in &q[..at] {
                        if r.key == 0 || w.key == 0 {
                            continue;
                        }
                        if (r.plus & w.plus) | (r.minus & w.minus) != 0 {
                            continue;
                        }
                        let x = r.plus | w.plus;
                        let y = r.minus | w.minus;
                        if x == y || x & y == 0 {
                            continue;
                        }
                        let id = self.idx(i, x, y);
                        let t = self.table[id];
                        if t != 0 && truth[t.unsigned_abs() as usize] == -t {
                            self.add(&[-r.key, -w.key, t]);
                            let rev = Rel {
                                plus: y & !x,
                                minus: x & !y,
                                key: -t,
                            };
                            self.conflicts.push((i, vec![(1, r), (1, w), (1, rev)]));
                            n += 1;
                            if n >= max_conf {
                                break 'terms;
                            }
                        }
                    }
                }
                if n > 0 && self.flags & 2048 != 0 {
                    complete = false;
                    continue;
                }
            }
            if self.flags & 32768 != 0 {
                if let Some(c) = self.core {
                    for b in 1..1024 {
                        let k = self.table[self.idx(i, c.base[i], b)].unsigned_abs() as usize;
                        if k < 2 || seen[k] {
                            continue;
                        }
                        seen[k] = true;
                        let r = self.cols[k].1;
                        need[i].push(if truth[k] > 0 { r } else { r.flip() });
                    }
                }
            }
            if self.flags & 512 != 0 {
                for g in 0..10 {
                    for h in 0..g {
                        let id = self.idx(i, 1 << g, 1 << h);
                        let t = self.table[id];
                        let k = t.unsigned_abs() as usize;
                        if k < 2 || seen[k] {
                            continue;
                        }
                        let r = self.cols[k].1;
                        need[i].push(if truth[k] > 0 { r } else { r.flip() });
                    }
                }
            }
            if self.flags & 8 != 0 {
                need[i].sort_unstable_by_key(|r| u32::MAX - counts[r.key.unsigned_abs() as usize]);
            }
            let mut rows = self.basis[i].clone();
            rows.extend_from_slice(&need[i]);
            let mut lp = Simplex::new();
            let mut n = 0;
            while let Some(cert) = lp.solve(&rows) {
                let cl: Vec<_> = cert
                    .iter()
                    .filter_map(|&(_, r)| if r.key != 0 { Some(-r.key) } else { None })
                    .collect();
                assert!(!cl.is_empty());
                self.add(&cl);
                let can_keep = cert[0].1.key != 0;
                self.conflicts.push((i, cert));
                n += 1;
                if n >= max_conf {
                    complete = false;
                    break;
                }
                if self.flags & 16 != 0 && can_keep {
                    // Discard only the offending constraint, keeping the feasible basis.
                    let omit = cl[0];
                    rows.retain(|r| r.key != -omit);
                } else {
                    rows.retain(|r| !cl.contains(&-r.key));
                    self.pivots += lp.pivots;
                    lp = Simplex::new();
                }
            }
            self.model[i] = lp.x;
            self.pivots += lp.pivots;
        }
        let n = self.conflicts.len() - before;
        if n == 0 || (complete && self.flags & 32 != 0) {
            if self.batch == 0 {
                return if n == 0 { -1 } else { 0 };
            }
            let additional = self.select(self.batch);
            if additional == 0 && n == 0 {
                return -2;
            }
            return additional as i32;
        }
        0
    }
    fn save(&self, path: &str) {
        let mut f = io::BufWriter::new(std::fs::File::create(path).unwrap());
        if let Some(c) = self.core {
            write!(
                f,
                "{{\"base\":{:?},\"tags\":{:?},\"order\":{},\"rule\":{},\"menu\":[",
                c.base, c.tags, c.ordering, c.rule
            )
            .unwrap();
        } else {
            write!(f, "{{\"prefix\":{:?},\"menu\":[", self.prefix).unwrap();
        }
        for (i, a) in self.menu.iter().enumerate() {
            if i > 0 {
                write!(f, ",").unwrap()
            }
            if self.floors[i] != 0 {
                write!(f, "\"{}{:x}\"", code(*a), self.floors[i]).unwrap();
            } else {
                write!(f, "\"{}\"", code(*a)).unwrap();
            }
        }
        write!(f, "],\"cuts\":[").unwrap();
        for (k, (i, c)) in self.conflicts.iter().enumerate() {
            if k > 0 {
                write!(f, ",").unwrap()
            }
            let rows: Vec<_> = c
                .iter()
                .map(|(t, r)| [*t, r.plus as i64, r.minus as i64])
                .collect();
            write!(f, "[{}, {:?}]", i, rows).unwrap();
        }
        if self.flags & 64 != 0 {
            write!(f, "],\"pivot\":{},\"mode\":", (self.flags >> 7) & 3).unwrap();
        } else {
            write!(f, "],\"mode\":").unwrap();
        }
        writeln!(f, "{}}}", self.flags & 7).unwrap();
    }
}
#[no_mangle]
pub unsafe extern "C" fn start(
    prefix: *const c_char,
    policy: i32,
    flags: i32,
    batch: i32,
) -> *mut Engine {
    let text = CStr::from_ptr(prefix).to_str().unwrap();
    Box::into_raw(Box::new(Engine::new(
        text,
        policy as usize,
        flags,
        batch as usize,
    )))
}
#[no_mangle]
pub unsafe extern "C" fn initiate(e: *mut Engine, menu: *const c_char, n: usize) {
    let e = &mut *e;
    for line in CStr::from_ptr(menu).to_str().unwrap().split_whitespace() {
        let mut a = [0usize; 4];
        assert!(line.len() == 10 || line.len() == 11);
        for (g, b) in line.bytes().take(10).enumerate() {
            if b != b'4' {
                a[(b - b'0') as usize] |= 1 << g;
            }
        }
        if !e.used.contains(&a) {
            let mask = if line.len() == 11 {
                Some(usize::from_str_radix(&line[10..], 16).unwrap())
            } else {
                Some(0)
            };
            e.block_as(a, mask)
        }
    }
    if n > 0 && e.core.is_none() {
        e.select(n);
    } else {
        e.theory();
    }
}
#[no_mangle]
pub unsafe extern "C" fn seedcuts(e: *mut Engine, data: *const i64, n: usize) {
    let e = &mut *e;
    let mut values = std::slice::from_raw_parts(data, n).iter().copied();
    while let Some(row) = values.next() {
        let i = row as usize;
        let size = values.next().unwrap();
        let mut cl = Vec::new();
        let mut proof = Vec::new();
        for _ in 0..size {
            let w = values.next().unwrap();
            let a = values.next().unwrap() as usize;
            let b = values.next().unwrap() as usize;
            assert!(w > 0 && i < 4 && a < 1024 && b < 1024 && a != b);
            let id = e.lit(i, a, b);
            cl.push(-id);
            proof.push((
                w,
                Rel {
                    plus: a,
                    minus: b,
                    key: id,
                },
            ));
        }
        if !cl.contains(&1) {
            e.add(&cl);
            e.conflicts.push((i, proof));
        }
    }
    e.theory();
}
#[no_mangle]
pub unsafe extern "C" fn refine(e: *mut Engine, truth: *const i32, n: usize, cap: usize) -> i32 {
    let e = &mut *e;
    let v = std::slice::from_raw_parts(truth, n);
    e.clauses.clear();
    e.refine(v, cap)
}
#[no_mangle]
pub unsafe extern "C" fn read_clauses(e: *mut Engine, info: *mut i32) -> *const i32 {
    let e = &mut *e;
    let data = std::slice::from_raw_parts_mut(info, 5);
    data.copy_from_slice(&[
        e.clauses.len() as i32,
        e.cols.len() as i32,
        e.menu.len() as i32,
        e.conflicts.len() as i32,
        e.pivots as i32,
    ]);
    e.clauses.as_ptr()
}
#[no_mangle]
pub unsafe extern "C" fn save(e: *mut Engine, path: *const c_char) {
    let text = CStr::from_ptr(path).to_str().unwrap();
    (&*e).save(text);
}
#[no_mangle]
pub unsafe extern "C" fn destroy(e: *mut Engine) {
    drop(Box::from_raw(e));
}
