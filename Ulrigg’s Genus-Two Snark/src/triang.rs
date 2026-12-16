//! Generate simple torus triangulations of minimum degree five by
//! canonical reductions, allowing temporary degree-four vertices.

use std::io::{self, BufRead, Write};
use std::time::Instant;
const N: usize = 22;
const M: usize = 3 * N;

#[derive(Clone, Copy)]
struct Bits(u32);
impl Iterator for Bits {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let q = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(q)
    }
}
#[derive(Clone)]
struct Map {
    n: usize,
    adj: [u32; N],
    d: [u8; N],
    step: [[u8; N]; N],
    low: u32,
    five: u32,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Flag {
    a: usize,
    b: usize,
    c: usize,
}
impl Flag {
    fn new(a: usize, b: usize, c: usize) -> Self {
        Self { a, b, c }
    }
}
type Perm = [u8; N];
fn id() -> Perm {
    std::array::from_fn(|i| i as u8)
}
#[inline(always)]
fn bit(i: usize) -> u32 {
    1u32 << i
}
impl Map {
    fn blank() -> Self {
        Self {
            n: 0,
            adj: [0; N],
            d: [0; N],
            step: [[0; N]; N],
            low: 0,
            five: 0,
        }
    }
    #[inline(always)]
    fn l(&self, x: usize, y: usize) -> usize {
        self.step[x][y] as usize
    }
    #[inline(always)]
    fn tri(&mut self, x: usize, y: usize, z: usize) {
        self.step[x][y] = z as u8;
        self.step[y][z] = x as u8;
        self.step[z][x] = y as u8;
    }
    #[inline(always)]
    fn setdeg(&mut self, x: usize, d: u8) {
        self.d[x] = d;
        self.low &= !bit(x);
        self.five &= !bit(x);
        if d == 4 {
            self.low |= bit(x)
        }
        if d == 5 {
            self.five |= bit(x)
        }
    }
    fn cycle(&self, x: usize) -> [usize; N] {
        let y = self.adj[x].trailing_zeros() as usize;
        let mut w = [0; N];
        let mut k = 0;
        let mut z = y;
        loop {
            w[k] = z;
            k += 1;
            z = self.l(x, z);
            if z == y {
                break;
            }
        }
        debug_assert_eq!(k, self.d[x] as usize);
        w
    }
    fn parse(s: &str) -> Self {
        let (n, rows) = s.trim().split_once(' ').unwrap();
        let mut g = Self::blank();
        g.n = n.parse().unwrap();
        for (x, v) in rows.split(',').enumerate() {
            for (i, b) in v.bytes().enumerate() {
                let y = (b - b'a') as usize;
                g.adj[x] |= bit(y);
                g.step[x][y] = v.as_bytes()[(i + 1) % v.len()] - b'a';
            }
            g.setdeg(x, v.len() as u8)
        }
        g.check();
        g
    }
    fn dump(&self) -> String {
        let mut w = vec![];
        for x in 0..self.n {
            w.push(
                self.cycle(x)[..self.d[x] as usize]
                    .iter()
                    .map(|&i| (b'a' + i as u8) as char)
                    .collect::<String>(),
            )
        }
        format!("{} {}", self.n, w.join(","))
    }
    fn check(&self) {
        assert_eq!(
            self.d.iter().map(|&d| d as usize).sum::<usize>(),
            self.n * 6
        );
        for i in 0..self.n {
            assert_eq!(self.d[i] as u32, self.adj[i].count_ones());
            assert!(self.d[i] >= 4 && self.adj[i] >> self.n == 0);
            assert_eq!(self.low & bit(i) != 0, self.d[i] == 4);
            assert_eq!(self.five & bit(i) != 0, self.d[i] == 5);
            let z = self.adj[i].trailing_zeros() as usize;
            let mut p = z;
            let mut visited = 0;
            loop {
                assert_eq!(visited & bit(p), 0);
                visited |= bit(p);
                assert_ne!(self.adj[p] & bit(i), 0);
                assert_ne!(p, i);
                let q = self.l(i, p);
                assert_eq!(self.l(p, q), i);
                assert_eq!(self.l(q, i), p);
                p = q;
                if p == z {
                    break;
                }
            }
            assert_eq!(visited, self.adj[i])
        }
    }
    #[inline]
    fn split(&self, x: usize, ring: &[usize; N], start: usize, len: usize) -> Self {
        let mut g = self.clone();
        let y = self.n;
        g.n += 1;
        let d = self.d[x] as usize;
        let a = ring[start];
        let mut prev = a;
        let mut mask = 0;
        let mut i = start;
        for _ in 1..len {
            i += 1;
            if i == d {
                i = 0
            }
            let v = ring[i];
            g.tri(y, prev, v);
            g.adj[v] ^= bit(x) | bit(y);
            mask |= bit(v);
            prev = v
        }
        i += 1;
        if i == d {
            i = 0
        }
        let b = ring[i];
        g.tri(y, prev, b);
        g.tri(x, a, y);
        g.tri(x, y, b);
        g.adj[y] = mask | bit(a) | bit(b) | bit(x);
        g.adj[x] ^= mask | bit(y);
        g.adj[a] |= bit(y);
        g.adj[b] |= bit(y);
        g.setdeg(x, (d - len + 2) as u8);
        g.setdeg(y, (len + 2) as u8);
        g.setdeg(a, g.d[a] + 1);
        g.setdeg(b, g.d[b] + 1);
        g
    }
    fn oct(&self, a: usize, b: usize, c: usize) -> Self {
        let mut h = self.clone();
        let x = h.n;
        let y = x + 1;
        let z = x + 2;
        h.n += 3;
        for (u, v, i, j, k) in [(a, b, x, y, z), (b, c, y, z, x), (c, a, z, x, y)] {
            // Inner vertex i is opposite u.
            h.adj[u] |= bit(j) | bit(k);
            h.adj[k] = bit(u) | bit(v) | bit(i) | bit(j);
            h.tri(u, v, k);
            h.tri(k, j, u);
            h.setdeg(u, h.d[u] + 2);
            h.setdeg(k, 4)
        }
        h.tri(x, y, z);
        h
    }
    #[inline(always)]
    fn legal(&self, u: usize, v: usize) -> bool {
        let a = self.l(u, v);
        let b = self.l(v, u);
        self.low & (bit(a) | bit(b)) == 0 && (self.adj[u] & self.adj[v]) == (bit(a) | bit(b))
    }
    #[inline(always)]
    fn key(&self, u: usize, v: usize, weak: bool) -> u32 {
        let a = self.l(u, v);
        let b = self.l(v, u);
        score(self.d[u], self.d[v], self.d[a], self.d[b], weak)
    }
    fn flags(&self, u: usize, v: usize, mut add: impl FnMut(Flag)) {
        let a = self.l(u, v);
        let b = self.l(v, u);
        for (i, j) in [(u, v), (v, u)] {
            if self.d[i] >= self.d[j] {
                if self.d[a] >= self.d[b] {
                    add(Flag::new(i, j, a))
                }
                if self.d[b] >= self.d[a] {
                    add(Flag::new(i, j, b))
                }
            }
        }
    }
    // A complete rooted code: normalize the first directed edge,
    // the incident face, then give consecutive numbers at first visit.
    fn label(&self, root: Flag, reference: Option<&[u8]>, code: &mut [u8]) -> Option<Perm> {
        let fwd = self.l(root.a, root.b) == root.c;
        let mut seen = [0u8; N];
        let mut order = [0; N];
        let mut p = [0u8; N];
        let mut hit = 2;
        let mut index = 0;
        let mut tie = reference.is_some();
        seen[root.a] = 1;
        seen[root.b] = 2;
        order[0] = root.a as u8;
        order[1] = root.b as u8;
        p[root.a] = root.b as u8;
        p[root.b] = root.a as u8;
        for k in 0..self.n {
            let x = order[k] as usize;
            let start = p[x] as usize;
            let mut y = start;
            for j in 0..=self.d[x] {
                let v = if j == 0 {
                    self.d[x] + 32
                } else {
                    y = if fwd { self.l(x, y) } else { self.l(y, x) };
                    if seen[y] == 0 {
                        order[hit] = y as u8;
                        hit += 1;
                        seen[y] = hit as u8;
                        p[y] = x as u8;
                    }
                    seen[y]
                };
                if tie {
                    let r = reference.unwrap()[index];
                    if v < r {
                        return None;
                    }
                    if v > r {
                        tie = false
                    }
                }
                code[index] = v;
                index += 1
            }
        }
        debug_assert_eq!(hit, self.n);
        Some(order)
    }
    fn orbit(&self, refs: &[Flag], rest: &[Flag]) -> Option<Vec<Perm>> {
        if refs.len() == 1 && rest.is_empty() {
            return Some(vec![]);
        }
        let mut best = [0; 7 * N];
        let mut code = [0; 7 * N];
        let mut orders: Vec<Perm> = vec![];
        for (inside, list) in [(true, refs), (false, rest)] {
            for &f in list {
                if let Some(order) = self.label(
                    f,
                    if orders.is_empty() { None } else { Some(&best) },
                    &mut code,
                ) {
                    if orders.is_empty() || code != best {
                        if !inside {
                            return None;
                        }
                        best = code;
                        orders.clear()
                    }
                    orders.push(order)
                }
            }
        }
        let first = &orders[0];
        let mut out = vec![];
        for x in orders.iter().skip(1) {
            let mut p = id();
            for i in 0..self.n {
                p[first[i] as usize] = x[i]
            }
            out.push(p)
        }
        Some(out)
    }
    fn seed_aut(&self) -> Vec<Perm> {
        let mut all = vec![];
        for i in 0..self.n {
            for j in Bits(self.adj[i]) {
                for c in [self.l(i, j), self.l(j, i)] {
                    all.push(Flag::new(i, j, c))
                }
            }
        }
        self.orbit(&all, &[]).unwrap()
    }
}
// Losing fewer degrees below five takes precedence. The weak score
// drops any bonus for having a four at an endpoint. It cannot
// decrease if some degrees increase without changing the four corners.
#[inline(always)]
fn score(x: u8, y: u8, a: u8, b: u8, weak: bool) -> u32 {
    let delta = 3 + usize::from(!weak && x.min(y) == 4) - usize::from(a == 5) - usize::from(b == 5);
    ((delta as u32) << 24)
        | (((a + b) as u32) << 17)
        | ((a.max(b) as u32) << 12)
        | (((x + y) as u32) << 5)
        | x.max(y) as u32
}
impl Map {
    fn canonical_edge(&self, x: usize, y: usize, priority: u32) -> Option<Vec<Perm>> {
        let mut rest = vec![];
        for a in 0..self.n {
            for b in Bits(self.adj[a] & (!0u32 << (a + 1))) {
                if (a == x && b == y) || !self.legal(a, b) {
                    continue;
                }
                let k = self.key(a, b, false);
                if k > priority {
                    return None;
                }
                if k == priority {
                    self.flags(a, b, |f| rest.push(f))
                }
            }
        }
        if rest.is_empty() && self.d[x] != self.d[y] && self.d[self.l(x, y)] != self.d[self.l(y, x)]
        {
            return Some(vec![]);
        }
        let mut refs = vec![];
        self.flags(x, y, |f| refs.push(f));
        self.orbit(&refs, &rest)
    }
    fn canonical_oct(&self, first: usize) -> Option<Vec<Perm>> {
        for a in 0..self.n {
            for b in Bits(self.adj[a] & (!0u32 << (a + 1))) {
                if self.legal(a, b) {
                    return None;
                }
            }
        }
        let mut refs = vec![];
        let mut rest = vec![];
        for a in Bits(self.low) {
            for b in Bits(self.low & self.adj[a]) {
                let c = self.l(a, b);
                if self.d[c] != 4 {
                    continue;
                }
                let p = self.l(b, a);
                let q = self.l(c, b);
                let r = self.l(a, c);
                if self.d[p].min(self.d[q]).min(self.d[r]) < 6 {
                    continue;
                }
                for (u, v) in [(a, b), (b, a)] {
                    let list = if a.min(b).min(c) == first {
                        &mut refs
                    } else {
                        &mut rest
                    };
                    list.push(Flag::new(u, v, c))
                }
            }
        }
        self.orbit(&refs, &rest)
    }
}
#[derive(Default, Clone)]
struct Counter {
    states: [u64; N],
    min5: [u64; N],
    tries: [u64; N],
    emitted: [u64; N],
    hist: [u64; N],
}

include!("rainbow.rs");
// Independent of the choice of canonical reduction. Maximize (three
// degrees, fourth degree across the edge, rooted code) over all flags.
// Two commutative checksums allow comparison between traversals.
#[derive(Clone, Default)]
struct Sum {
    add: u64,
    xor: u64,
}
impl Sum {
    fn push(&mut self, g: &Map) {
        let mut rank = 0u32;
        let mut flags = [Flag::new(0, 0, 0); 4 * M];
        let mut count = 0;
        let greatest = *g.d[..g.n].iter().max().unwrap();
        for x in 0..g.n {
            if g.d[x] != greatest {
                continue;
            }
            for y in Bits(g.adj[x]) {
                let (a, b) = (g.l(x, y), g.l(y, x));
                let key = ((g.d[y] as u32) << 10)
                    | ((g.d[a].max(g.d[b]) as u32) << 5)
                    | g.d[a].min(g.d[b]) as u32;
                if key < rank {
                    continue;
                }
                if key > rank {
                    rank = key;
                    count = 0
                }
                if g.d[a] >= g.d[b] {
                    flags[count] = Flag::new(x, y, a);
                    count += 1
                }
                if g.d[b] >= g.d[a] {
                    flags[count] = Flag::new(x, y, b);
                    count += 1
                }
            }
        }
        let mut code = [0; 7 * N];
        let mut best = [0; 7 * N];
        for f in &flags[..count] {
            if g.label(*f, Some(&best), &mut code).is_some() {
                best = code
            }
        }
        let mut a = 0xcbf29ce484222325u64;
        let mut b = 0x94d049bb133111ebu64;
        for &i in &best[..7 * g.n] {
            a = (a ^ i as u64).wrapping_mul(0x100000001b3);
            b = (b ^ i as u64)
                .rotate_left(13)
                .wrapping_mul(0x9e3779b97f4a7c15)
        }
        self.add = self.add.wrapping_add(a);
        self.xor ^= b;
    }
}

struct Task {
    checks: [Sum; 2],
    stats: Totals,
    limit: usize,
    c: Counter,
    start: Instant,
    mode: usize,
    checkpoint: usize,
    mod_index: usize,
    modulus: usize,
    prefix: u64,
}
struct Bounds {
    cap: [u32; N],
    edges: [u32; M],
    m: usize,
}
impl Bounds {
    fn new(g: &Map) -> Self {
        // Keep the best score ignoring any bonus for degree-four endpoints.
        // For each split center x, ignore all faces using x.
        let mut out = Bounds {
            cap: [0; N],
            edges: [0; M],
            m: 0,
        };
        let mut greatest = 0;
        let mut all = !0u32;
        for a in 0..g.n {
            for b in Bits(g.adj[a] & (!0u32 << (a + 1))) {
                if !g.legal(a, b) {
                    continue;
                }
                let q = g.key(a, b, true);
                let face = bit(a) | bit(b) | bit(g.l(a, b)) | bit(g.l(b, a));
                if q >= 3 << 24 {
                    out.edges[out.m] = face;
                    out.m += 1;
                }
                if q > greatest {
                    for i in Bits(face & !all) {
                        out.cap[i] = greatest
                    }
                    greatest = q;
                    all = face;
                } else {
                    for i in Bits(all & !face) {
                        out.cap[i] = out.cap[i].max(q)
                    }
                }
            }
        }
        for i in Bits((bit(g.n) - 1) & !all) {
            out.cap[i] = greatest
        }
        out
    }
    fn cover(&self, used: u32, rem: u32, index: usize) -> bool {
        let mut i = index;
        while i < self.m {
            let f = self.edges[i];
            i += 1;
            if f & used != 0 {
                continue;
            }
            if rem == 0 {
                return false;
            }
            if rem == 1 {
                let mut s = f;
                for &e in &self.edges[i..self.m] {
                    if e & used == 0 {
                        s &= e;
                        if s == 0 {
                            return false;
                        }
                    }
                }
                return true;
            }
            for x in Bits(f) {
                if self.cover(used | bit(x), rem - 1, i) {
                    return true;
                }
            }
            return false;
        }
        true
    }
}
fn respect(aut: &[Perm], x: usize, y: usize, z: usize, face: bool) -> bool {
    if aut.is_empty() {
        return true;
    }
    let key = |u: usize, v: usize, w: usize| {
        let mut a = [u, v, w];
        if face {
            a.sort_unstable()
        } else {
            a[1..].sort_unstable()
        }
        a
    };
    let base = key(x, y, z);
    aut.iter()
        .all(|a| key(a[x] as usize, a[y] as usize, a[z] as usize) >= base)
}
impl Task {
    fn visit(&mut self, g: &Map, aut: &[Perm], previous: usize) {
        let n = g.n;
        let rem = self.limit - n;
        if previous < self.checkpoint && n >= self.checkpoint {
            let test = self.prefix % self.modulus as u64;
            self.prefix += 1;
            if test != self.mod_index as u64 {
                return;
            }
        }
        if self.mode & 1 != 0 {
            g.check()
        }
        self.c.states[n] += 1;
        let lows = g.low.count_ones() as usize;
        if lows == 0 {
            self.c.min5[n] += 1;
            if self.mode & 8 != 0 && rem <= 1 {
                g.check();
                self.stats.process(g, rem == 1)
            }
            if self.mode & 16 != 0 && rem <= 1 {
                self.checks[rem].push(g)
            }
            if n == self.limit {
                if self.mode & 2 != 0 {
                    println!("{}", g.dump())
                }
                self.c.hist[g.five.count_ones() as usize] += 1;
            }
        }
        if rem == 0 {
            return;
        }
        let bounds = Bounds::new(g);
        // All safe four-corner sets must be hit by the time the first
        // degree-four count drops, if it ever needs to drop.
        let clear = lows == 0 && rem <= 4 && !bounds.cover(0, rem as u32, 0);
        if lows > 0 {
            let room = (rem + 1).saturating_sub(lows.div_ceil(2));
            if room <= 4 && !bounds.cover(0, room as u32, 0) {
                return;
            }
        }
        self.c.emitted[n] += 1;
        for x in 0..n {
            let d = g.d[x] as usize;
            let ring = g.cycle(x);
            let mut can = [true; 4];
            if rem <= 4 && !clear {
                for change in 0..4 {
                    let Some(z) = (lows + 1).checked_sub(change) else {
                        continue;
                    };
                    if z > 2 * (rem - 1) {
                        can[change] = false;
                        continue;
                    }
                    if z > 0 {
                        let room = rem - z.div_ceil(2);
                        can[change] = bounds.cover(bit(x), room as u32, 0)
                    }
                }
            }
            for i in 0..d {
                let a = ring[i];
                for k in 2..=d / 2 {
                    if k * 2 == d && i >= k {
                        continue;
                    }
                    let b = ring[(i + k) % d];
                    let gain = usize::from(g.d[a] == 4) + usize::from(g.d[b] == 4);
                    let u = usize::from(k == 2);
                    let f = lows + u - gain;
                    if f > 2 * (rem - 1) || clear && f > 0 || !can[gain + 1 - u] {
                        continue;
                    }
                    let rank = score(
                        (k + 2) as u8,
                        (d - k + 2) as u8,
                        g.d[a] + 1,
                        g.d[b] + 1,
                        false,
                    );
                    if rank < bounds.cap[x] || !respect(aut, x, a, b, false) {
                        continue;
                    }
                    let h = g.split(x, &ring, i, k);
                    self.c.tries[n + 1] += 1;
                    if let Some(group) = h.canonical_edge(x, n, rank) {
                        self.visit(&h, &group, n);
                    }
                }
            }
        }
        if rem >= 3 && lows <= 2 * (rem - 3) && !clear {
            for a in 0..n {
                for b in Bits(g.adj[a] & (!0u32 << (a + 1))) {
                    let c = g.l(a, b);
                    if c <= a {
                        continue;
                    }
                    let m = bit(a) | bit(b) | bit(c);
                    let f = lows + 3 - (m & g.low).count_ones() as usize;
                    if f > 2 * (rem - 3) || !respect(aut, a, b, c, true) {
                        continue;
                    }
                    if bounds.cap[a] != 0 {
                        continue;
                    }
                    let h = g.oct(a, b, c);
                    if let Some(group) = h.canonical_oct(n) {
                        self.visit(&h, &group, n)
                    }
                }
            }
        }
    }
}
fn main() {
    let args: Vec<_> = std::env::args()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap())
        .collect();
    let mut run = Task {
        checks: Default::default(),
        stats: Totals::default(),
        limit: args[0],
        c: Counter::default(),
        start: Instant::now(),
        mode: args.get(1).copied().unwrap_or(0),
        checkpoint: args.get(2).copied().unwrap_or(0),
        mod_index: args.get(3).copied().unwrap_or(0),
        modulus: args.get(4).copied().unwrap_or(1),
        prefix: 0,
    };
    let end = run.limit;
    assert!((7..N).contains(&end) && run.mod_index < run.modulus);
    if run.modulus > 1 {
        assert!((1..=end - 1).contains(&run.checkpoint))
    }
    for (k, s) in io::stdin().lock().lines().enumerate() {
        let g = Map::parse(&s.unwrap());
        if run.mode & 4 != 0 {
            eprintln!(
                "root {k} {:?} min5={} prefixes={}",
                run.start.elapsed(),
                run.c.min5[end],
                run.prefix
            )
        }
        if g.n <= end {
            run.visit(&g, &g.seed_aut(), 0)
        }
    }
    for (i, s) in run.checks.iter().enumerate() {
        eprintln!("sig {} {} {}", end - i, s.add, s.xor)
    }
    let t = &run.stats;
    eprintln!(
        "covered={} trials={} pairs={} wheels={} paints={} fallbacks={} hits={}",
        t.count, t.trials, t.pairs, t.wheels, t.paints, t.fallbacks, t.hits
    );
    let c = &run.c;
    for n in 7..=run.limit {
        eprintln!(
            "V {n} tries={} reached={} emitted={} min5={}",
            c.tries[n], c.states[n], c.emitted[n], c.min5[n]
        );
    }
    eprintln!(
        "vertices={end} count={} hist={:?} prefixes={} elapsed={:?}",
        c.min5[end],
        c.hist,
        run.prefix,
        run.start.elapsed()
    )
}
