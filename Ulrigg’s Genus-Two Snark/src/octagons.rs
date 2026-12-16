//! Enumerate marked eight-sided disks after a K4 or K5 has been cut
//! out of a punctured torus. The root is oriented, with the octagon
//! positions 0,...,7 fixed. All interior vertices have degree >= 5.
use std::collections::HashMap;
use std::io::{self, Write};
use std::time::Instant;
const V: usize = 30;
const L: usize = 2 * V;
const K: usize = 3 * V;
type Border = [u8; V];
type Face = [u8; 3];
const EXACT: u8 = 8;
#[derive(Clone, Copy, Default)]
struct Node {
    id: usize,
    shift: usize,
}
#[derive(Clone, Copy)]
struct Branch {
    pos: usize, // 0 if the new triangle introduces an interior vertex
    first: Node,
    second: Node,
    ways: u64,
}
struct Rule {
    list: Vec<Branch>,
    ways: u64,
}
struct Table {
    ids: HashMap<(u8, u8, Border), usize>,
    data: Vec<Rule>,
}
impl Table {
    fn new() -> Self {
        Self {
            ids: HashMap::new(),
            data: vec![
                Rule {
                    list: vec![],
                    ways: 0,
                },
                Rule {
                    list: vec![],
                    ways: 1,
                },
            ],
        }
    }
    // Each boundary slot requests at least t more triangle incidences
    // in the subdisk, or exactly t if bit 3 is set. The empty digon
    // denotes one side, without triangles.
    fn build(&mut self, mut a: Border, b: usize, h: usize) -> Node {
        if b == 2 {
            return Node {
                id: usize::from(h == 0 && a[0] & 7 == 0 && a[1] & 7 == 0),
                shift: 0,
            };
        }
        let mut total = 0;
        for r in &mut a[..b] {
            if *r == EXACT {
                return Node::default();
            }
            if *r == 0 {
                *r = 1
            }
            total += (*r & 7) as usize;
        }
        if total > 3 * b + h - 6 {
            return Node::default();
        }
        // Rotate the boundary. Any deterministic choice of a side works.
        // An exact, small debt often forces an ear.
        let mut shift = 0;
        let mut least = 255;
        for i in 0..b {
            let wt = |d: u8| if d >= EXACT { d - EXACT } else { 4 + d };
            let s = wt(a[i]) + wt(a[if i > 0 { i - 1 } else { b - 1 }]);
            if s < least {
                least = s;
                shift = i
            }
        }
        a[..b].rotate_left(shift);
        a[b..].fill(0);
        let key = (h as u8, b as u8, a);
        if let Some(&id) = self.ids.get(&key) {
            return Node { id, shift };
        }
        let mut list = Vec::new();
        let mut ways = 0;
        a[0] -= 1;
        a[b - 1] -= 1;
        if h > 0 {
            a[b] = 4;
            let first = self.build(a, b + 1, h - 1);
            let nr = self.data[first.id].ways;
            if nr != 0 {
                list.push(Branch {
                    pos: 0,
                    first,
                    second: Node { id: 1, shift: 0 },
                    ways: nr,
                });
                ways += nr
            }
        }
        for i in 1..b - 1 {
            let tip = a[i] - 1;
            let k = tip & 7;
            for z in 0..=k {
                let mut left = a;
                left[i] = if z < k || tip >= EXACT { EXACT | z } else { z };
                let mut right = [0; V];
                right[..b - i].copy_from_slice(&a[i..b]);
                right[0] = tip - z;
                for j in 0..=h {
                    if i == 1 && j != 0 || i + 2 == b && j != h {
                        continue;
                    }
                    let first = self.build(left, i + 1, j);
                    if first.id == 0 {
                        continue;
                    }
                    let second = self.build(right, b - i, h - j);
                    if second.id == 0 {
                        continue;
                    }
                    let nr = self.data[first.id].ways * self.data[second.id].ways;
                    list.push(Branch {
                        pos: i,
                        first,
                        second,
                        ways: nr,
                    });
                    ways += nr
                }
            }
        }
        let id = if ways == 0 {
            0
        } else {
            let v = self.data.len();
            self.data.push(Rule { list, ways });
            v
        };
        self.ids.insert(key, id);
        Node { id, shift }
    }
    fn start(&mut self, h: usize) -> Node {
        let mut a = [0; V];
        a[..8].fill(2);
        self.build(a, 8, h)
    }
}
#[derive(Clone, Copy, Default)]
struct Part {
    id: usize,
    len: usize,
    bd: Border,
}
impl Part {
    fn make(t: Node, s: &[u8]) -> Self {
        let mut bd = [0; V];
        let len = s.len();
        bd[..len].copy_from_slice(s);
        bd[..len].rotate_left(t.shift);
        Self { id: t.id, len, bd }
    }
}
#[derive(Clone)]
struct Disk {
    n: usize,
    tri: [Face; L],
    adj: [u32; V],
    nc: usize,
}
impl Disk {
    fn blank() -> Self {
        let mut adj = [0; V];
        for i in 0..8 {
            adj[i] = (1 << ((i + 7) % 8)) | (1 << ((i + 1) % 8))
        }
        Self {
            n: 8,
            tri: [[0; 3]; L],
            adj,
            nc: 0,
        }
    }
    fn edge(&mut self, a: usize, b: usize) {
        self.adj[a] ^= 1 << b;
        self.adj[b] ^= 1 << a
    }
    fn ok(&self, a: usize, b: usize) -> bool {
        (a >= 8 || b >= 8) && self.adj[a] & (1 << b) == 0
    }
    fn check(&self) {
        assert_eq!(self.nc, 2 * self.n - 10);
        let mut seen = [0; V];
        for &[a, b, c] in &self.tri[..self.nc] {
            for (x, y) in [(a, b), (b, c), (c, a)] {
                assert!(x != y && seen[x as usize] & (1u32 << y) == 0);
                seen[x as usize] |= 1 << y
            }
        }
        for x in 0..self.n {
            if x < 8 {
                let z = 1u32 << ((x + 7) % 8);
                assert!(seen[x] & z == 0);
                seen[x] |= z;
                assert_eq!((seen[x] & 255).count_ones(), 2)
            } else {
                assert!(seen[x].count_ones() >= 5)
            }
            assert_eq!(self.adj[x], seen[x])
        }
    }
    fn current(&self) -> String {
        self.tri[..self.nc]
            .iter()
            .map(|t| t.map(|i| i.to_string()).join(","))
            .collect::<Vec<_>>()
            .join(" ")
    }
}
#[derive(Default)]
struct Count {
    marked: u64,
    skipped: u64,
    disks: u64,
    chosen: u64,
    overlap: [u64; 3],
    tested: [u64; 3],
    failed: u64,
    solutions: u64,
    special: u64,
}
struct Walk<'a> {
    table: &'a Table,
    stats: Count,
    options: usize,
    job: u64,
    parts: u64,
    number: u64,
}
impl Walk<'_> {
    fn visit(&mut self, d: &mut Disk, w: Part, stack: &mut [Part; L], top: usize, weight: u64) {
        let b = w.len;
        let x = w.bd[0] as usize;
        let y = w.bd[b - 1] as usize;
        for step in &self.table.data[w.id].list {
            let i = step.pos;
            let z = if i == 0 { d.n } else { w.bd[i] as usize };
            let xz = i != 1;
            let yz = i == 0 || i != b - 2;
            if (xz && !d.ok(x, z)) || (yz && !d.ok(y, z)) {
                self.stats.skipped += step.ways * weight;
                continue;
            }
            if xz {
                d.edge(x, z)
            }
            if yz {
                d.edge(y, z)
            }
            d.tri[d.nc] = [y as u8, x as u8, z as u8];
            d.nc += 1;
            if i == 0 {
                d.n += 1;
                let mut bd = w.bd;
                bd[b] = z as u8;
                self.visit(d, Part::make(step.first, &bd[..b + 1]), stack, top, weight);
                d.n -= 1;
            } else {
                let a = step.first;
                let c = step.second;
                if a.id > 1 && c.id > 1 {
                    let saved = stack[top];
                    stack[top] = Part::make(c, &w.bd[i..b]);
                    self.visit(
                        d,
                        Part::make(a, &w.bd[..=i]),
                        stack,
                        top + 1,
                        weight * self.table.data[c.id].ways,
                    );
                    stack[top] = saved;
                } else if a.id > 1 {
                    self.visit(d, Part::make(a, &w.bd[..=i]), stack, top, weight);
                } else if c.id > 1 {
                    self.visit(d, Part::make(c, &w.bd[i..b]), stack, top, weight);
                } else if top > 0 {
                    let p = stack[top - 1];
                    self.visit(d, p, stack, top - 1, weight / self.table.data[p.id].ways)
                } else {
                    assert_eq!(weight, 1);
                    self.done(d)
                }
            }
            d.nc -= 1;
            if xz {
                d.edge(x, z)
            }
            if yz {
                d.edge(y, z)
            }
        }
    }
}

// The same triangle exposure method used in rainbow.rs, here
// adapted to edge counts up to 90 with a 128-bit edge set.
// A cubic graph is specified by its three edge indices at each vertex.
// For a search plan, expose vertices in a connected order. Propagation
// steps having two old legs come first, before any binary choice.
const ROWS: usize = 2 * V;
type Trio = [u8; 3];
type Paint = [u8; K];
#[derive(Clone)]
struct Cubic {
    n: usize,
    rows: [Trio; ROWS],
}
impl Cubic {
    fn new(n: usize) -> Self {
        Self {
            n,
            rows: [[0; 3]; ROWS],
        }
    }
    fn check(&self, p: &Paint) {
        let mut counts = [0; K];
        for row in &self.rows[..self.n] {
            let mut seen = 0u32;
            for &a in row {
                seen |= 1u32 << p[a as usize];
                counts[a as usize] += 1
            }
            assert_eq!(seen, 14)
        }
        assert!(counts[..3 * self.n / 2].iter().all(|x| *x == 2))
    }
}
#[derive(Clone, Copy, Default)]
struct Step {
    x: u8,
    y: u8,
    z: u8,
    k: u8,
}
struct Plan {
    n: usize,
    steps: [Step; ROWS],
}
impl Plan {
    fn new(g: &Cubic) -> Self {
        // Sets of rows incident with each edge and number of colored legs.
        let mut inc = [0u64; K];
        for (i, r) in g.rows[..g.n].iter().enumerate() {
            for &v in r {
                inc[v as usize] |= 1u64 << i
            }
        }
        let mut used = 0u128;
        let mut one = 0u64;
        let mut two = 0u64;
        let mut three = 0u64;
        let mut pool = (1u64 << g.n) - 1;
        let mut s = Self {
            n: g.n,
            steps: [Step::default(); ROWS],
        };
        for slot in &mut s.steps[..g.n] {
            let (i, k) = if two != 0 {
                (two.trailing_zeros(), 2)
            } else if three != 0 {
                (three.trailing_zeros(), 3)
            } else if one != 0 {
                // Choose a vertex sharing a neighbor with the exposed set
                // when possible, so that the next step is forced.
                let mut pick = one.trailing_zeros();
                let mut m = one;
                while m != 0 {
                    let j = m.trailing_zeros();
                    m &= m - 1;
                    let [a, b, c] = g.rows[j as usize];
                    if (inc[a as usize] | inc[b as usize] | inc[c as usize]) & (one ^ (1u64 << j))
                        != 0
                    {
                        pick = j;
                        break;
                    }
                }
                (pick, 1)
            } else {
                (pool.trailing_zeros(), 0)
            };
            let i = i as usize;
            let mask = !(1u64 << i);
            one &= mask;
            two &= mask;
            three &= mask;
            pool &= mask;
            let [mut x, mut y, mut z] = g.rows[i];
            if k == 1 {
                if used & (1u128 << y) != 0 {
                    std::mem::swap(&mut x, &mut y)
                } else if used & (1u128 << z) != 0 {
                    std::mem::swap(&mut x, &mut z)
                }
            }
            if k == 2 {
                if used & (1u128 << y) == 0 {
                    std::mem::swap(&mut y, &mut z)
                } else if used & (1u128 << x) == 0 {
                    std::mem::swap(&mut x, &mut z)
                }
            }
            *slot = Step { x, y, z, k };
            for &u in &[x, y, z][k as usize..] {
                let r = inc[u as usize] & mask;
                debug_assert_eq!((r & pool).count_ones(), 1);
                let seen = one | two;
                three |= two & r;
                two ^= r & seen;
                one = (one & !r) | (r & !seen);
                used |= 1u128 << u
            }
        }
        s
    }
    #[inline]
    fn attempt(&self, seed: u32, p: &mut Paint) -> bool {
        self.rec(0, seed, p)
    }
    fn rec(&self, mut i: usize, mut seed: u32, p: &mut Paint) -> bool {
        while i < self.n {
            let Step { x, y, z, k } = self.steps[i];
            i += 1;
            let (x, y, z) = (x as usize, y as usize, z as usize);
            match k {
                2 => {
                    let c = p[x] ^ p[y];
                    if c == 0 {
                        return false;
                    }
                    p[z] = c
                }
                1 => {
                    let t = p[x];
                    let c = if seed & 1 == 0 {
                        [0, 2, 3, 1][t as usize]
                    } else {
                        [0, 3, 1, 2][t as usize]
                    };
                    seed >>= 1;
                    p[y] = c;
                    p[z] = t ^ c;
                    if self.rec(i, seed, p) {
                        return true;
                    }
                    p[z] = c;
                    p[y] = t ^ c
                }
                3 => {
                    if p[x] ^ p[y] != p[z] {
                        return false;
                    }
                }
                _ => {
                    p[x] = 1;
                    p[y] = 2;
                    p[z] = 3
                }
            }
        }
        true
    }
}

// Index the undirected edges of the disk, identifying the two copies
// of each diagonal. The first six variables represent the four
// remaining ends (indices 0..3) and the two identified pairs (4,5).
type Grid = [[u8; V]; V];
const ABSENT: u8 = u8::MAX;
struct Index {
    edge: Grid,
    row: Grid,
    other: Grid,
    network: Cubic,
    ab: [(usize, usize); K],
    count: usize,
}
impl Index {
    fn trace(d: &Disk) -> Self {
        let mut s = Index {
            edge: [[ABSENT; V]; V],
            row: [[ABSENT; V]; V],
            other: [[ABSENT; V]; V],
            network: Cubic::new(d.nc),
            ab: [(0, 0); K],
            count: 6,
        };
        for i in 0..8 {
            let j = (i + 1) % 8;
            let n = if i % 2 == 0 { i / 2 } else { 4 + (i / 2) % 2 };
            s.edge[i][j] = n as u8;
            s.edge[j][i] = n as u8
        }
        for (j, t) in d.tri[..d.nc].iter().enumerate() {
            for i in 0..3 {
                let (a, b) = (t[i] as usize, t[(i + 1) % 3] as usize);
                if s.edge[a][b] == ABSENT {
                    s.edge[a][b] = s.count as u8;
                    s.edge[b][a] = s.count as u8;
                    s.ab[s.count] = (a, b);
                    s.count += 1
                }
                s.other[a][b] = t[(i + 2) % 3];
                s.row[a][b] = j as u8;
                s.network.rows[j][i] = s.edge[a][b]
            }
        }
        assert_eq!(2 * s.count, 3 * d.nc + 4);
        s
    }
    fn closure(&self) -> Cubic {
        let mut h = self.network.clone();
        let m = self.count as u8;
        h.rows[h.n] = [0, 2, m];
        h.rows[h.n + 1] = [1, 3, m];
        h.n += 2;
        h
    }
    fn wheel(&self) -> Cubic {
        let mut h = self.network.clone();
        for i in 0..4 {
            h.rows[h.n + i] = [
                i as u8,
                (self.count + i) as u8,
                (self.count + (i + 1) % 4) as u8,
            ]
        }
        h.n += 4;
        h
    }
    fn square(&self, e: usize) -> [u8; 4] {
        let (x, y) = self.ab[e];
        let a = self.other[x][y] as usize;
        let b = self.other[y][x] as usize;
        [
            self.edge[x][a],
            self.edge[a][y],
            self.edge[y][b],
            self.edge[b][x],
        ]
    }
    fn open(&self, h: &Cubic, e: usize) -> Cubic {
        let (x, y) = self.ab[e];
        let [a, b, c, d] = self.square(e);
        let mut g = h.clone();
        g.rows[self.row[x][y] as usize] = [a, c, e as u8];
        g.rows[self.row[y][x] as usize] = [b, d, e as u8];
        g
    }
    fn link(&self, d: &Disk, y: usize) -> [usize; 5] {
        let mut z = d.adj[y].trailing_zeros() as usize;
        let s = std::array::from_fn(|_| {
            let cur = z;
            z = self.other[y][cur] as usize;
            cur
        });
        assert_eq!(z, s[0]);
        s
    }
    fn insert(&self, h: &Cubic, y: usize, v: [usize; 5]) -> Cubic {
        let mut g = h.clone();
        let [c, p, u, l, d] = v;
        let [bp, bu, ab, au, al] = v.map(|x| self.edge[y][x]);
        let m = (3 * g.n / 2) as u8;
        let bc = m + 1;
        let ad = m + 2;
        let id = |x: usize| self.row[y][x] as usize;
        g.rows[id(c)] = [bc, bp, self.edge[c][p]];
        g.rows[id(p)] = [bp, bu, self.edge[p][u]];
        g.rows[id(u)] = [ab, bu, au];
        g.rows[id(l)] = [al, au, self.edge[u][l]];
        g.rows[id(d)] = [al, ad, self.edge[l][d]];
        g.rows[g.n] = [ab, self.edge[d][c], m];
        g.rows[g.n + 1] = [bc, ad, m];
        g.n += 2;
        g
    }
}
impl Count {
    fn direct(&mut self, d: &Disk, h: Cubic, kind: usize, x: usize, y: usize) {
        let mut colors = [0; K];
        self.special += 1;
        if Plan::new(&h).attempt(0, &mut colors) {
            h.check(&colors)
        } else {
            self.failed += 1;
            println!("candidate {} {} {} {}", kind, x, y, d.current());
            io::stdout().flush().unwrap()
        }
    }
    fn run(&mut self, d: &Disk, repeats: usize) {
        let g = Index::trace(d);
        if repeats == 0 {
            self.tested[0] += 1;
            self.direct(d, g.closure(), 0, 0, 0)
        }
        let wheel = g.wheel();
        let mut open = 0u128;
        if repeats == 1 {
            for (x, y) in [(0, 3), (1, 6), (2, 5), (4, 7)] {
                let t = d.adj[x] & d.adj[y] & !255;
                if t != 0 {
                    let z = t.trailing_zeros() as usize;
                    open = (1u128 << g.edge[x][z]) | (1u128 << g.edge[y][z])
                }
            }
            assert_eq!(open.count_ones(), 2);
        } else {
            open = (1u128 << g.count) - (1u128 << 6)
        }
        self.tested[1] += u64::from(open.count_ones());
        let mut links = [[0usize; 5]; V];
        let mut at = [0u8; V];
        let mut left = 0usize;
        if repeats == 0 {
            for y in 8..d.n {
                if d.adj[y].count_ones() == 5 {
                    links[y] = g.link(d, y);
                    at[y] = 31;
                    left += 5
                }
            }
            self.tested[2] += left as u64;
        }
        let plan = Plan::new(&wheel);
        let mut p = [0; K];
        let mut seed = 12345u32;
        for _ in 0..12 {
            if !plan.attempt(seed, &mut p) {
                break;
            }
            seed = seed.rotate_left(9).wrapping_mul(0x9e3779b9);
            wheel.check(&p);
            self.solutions += 1;
            let mut todo = open;
            while todo != 0 {
                let j = todo.trailing_zeros() as usize;
                todo &= todo - 1;
                let [a, _, c, _] = g.square(j);
                if p[a as usize] != p[c as usize] {
                    open ^= 1u128 << j
                }
            }
            if left != 0 {
                for y in 8..d.n {
                    if at[y] == 0 {
                        continue;
                    }
                    let mut counts = [0; 4];
                    let v = &links[y];
                    let col: [usize; 5] =
                        std::array::from_fn(|i| p[g.edge[v[i]][v[(i + 1) % 5]] as usize] as usize);
                    for x in col {
                        counts[x] += 1
                    }
                    for i in 0..5 {
                        if at[y] & (1 << i) != 0 && counts[col[(i + 4) % 5]] == 1 {
                            at[y] ^= 1 << i;
                            left -= 1
                        }
                    }
                }
            }
            if left == 0 && open == 0 {
                return;
            }
        }
        while open != 0 {
            let j = open.trailing_zeros() as usize;
            open &= open - 1;
            let (x, y) = g.ab[j];
            self.direct(d, g.open(&wheel, j), 1, x, y)
        }
        for y in 8..d.n {
            for i in 0..5 {
                if at[y] & (1 << i) != 0 {
                    let mut v = links[y];
                    v.rotate_left(i);
                    self.direct(d, g.insert(&wheel, y, v), 2, y, v[2])
                }
            }
        }
    }
}

impl Walk<'_> {
    fn done(&mut self, d: &Disk) {
        self.stats.disks += 1;
        // Position i is joined to i+1. Edges at odd positions are
        // paired with their antipodes. The order-eight symmetry
        // group preserves this distinction. Compare degree vectors only.
        let occ = |s: usize, k: usize| {
            let mut z = 0u64;
            for i in 0..8 {
                z = (z << 5) | d.adj[(s + k * i) % 8].count_ones() as u64
            }
            z
        };
        if self.options & 1 == 0 {
            let first = occ(0, 1);
            for h in 0..4 {
                if occ(2 * h, 1) < first || occ(2 * h + 1, 7) < first {
                    return;
                }
            }
        }
        self.stats.chosen += 1;
        // The vertices of the octagon read b,a,c,b,d,c,a,d.
        let mut repeats = 0;
        for (i, j) in [(0, 3), (1, 6), (2, 5), (4, 7)] {
            repeats += (d.adj[i] & d.adj[j] & !255).count_ones() as usize
        }
        self.stats.overlap[repeats.min(2)] += 1;
        if repeats >= 2 {
            return;
        }
        let process = self.number % self.parts == self.job;
        self.number += 1;
        if !process {
            return;
        }
        self.stats.marked += 1;
        d.check();
        if self.options & 2 != 0 {
            println!("{}", d.current())
        }
        if self.options & 4 != 0 {
            self.stats.run(d, repeats)
        }
    }
}
fn main() {
    let start = Instant::now();
    let mut args = std::env::args()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap());
    let h = args.next().unwrap();
    let options = args.next().unwrap_or(4);
    let job = args.next().unwrap_or(0) as u64;
    let parts = args.next().unwrap_or(1) as u64;
    assert!(h >= 1 && h <= 20 && job < parts);
    let mut t = Table::new();
    let p = t.start(h);
    let total = t.data[p.id].ways;
    eprintln!(
        "grammar {} states {} productive {} derivations {} elapsed {:?}",
        h,
        t.ids.len(),
        t.data.len(),
        total,
        start.elapsed()
    );
    if options & 8 != 0 {
        return;
    }
    drop(std::mem::take(&mut t.ids));
    let mut run = Walk {
        table: &t,
        stats: Count::default(),
        options,
        job,
        parts,
        number: 0,
    };
    let mut stack = [Part::default(); L];
    run.visit(
        &mut Disk::blank(),
        Part::make(p, &[0, 1, 2, 3, 4, 5, 6, 7]),
        &mut stack,
        0,
        1,
    );
    let c = run.stats;
    assert_eq!(c.skipped + c.disks, total);
    assert_eq!(c.overlap.iter().sum::<u64>(), c.chosen);
    assert_eq!(c.overlap[0] + c.overlap[1], run.number);
    eprintln!("raw {} rejected {} disks {} chosen {} zero {} one {} more {} processed {} k4 {} k5a {} k5b {} colors {} extra {} hits {} elapsed {:?}",
    total,c.skipped,c.disks,c.chosen,c.overlap[0],c.overlap[1],c.overlap[2],c.marked,c.tested[0],c.tested[1],c.tested[2],c.solutions,c.special,c.failed,start.elapsed())
}
