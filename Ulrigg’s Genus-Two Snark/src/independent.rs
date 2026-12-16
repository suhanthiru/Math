//! Independent search using explicit cyclic rows and a different
//! canonical contraction. Tait witnesses come from perfect matchings.
use std::io::{self, BufRead, Write};
use std::time::Instant;
const V: usize = 22;
const E: usize = 64;
type Row = [u8; V];
#[derive(Clone)]
struct Tri {
    n: usize,
    rot: [Row; V],
    size: Row,
    nbr: [u32; V],
}
#[inline(always)]
fn mark(x: usize) -> u32 {
    1 << x
}
#[inline(always)]
fn next(j: usize, d: usize) -> usize {
    if j + 1 == d {
        0
    } else {
        j + 1
    }
}
#[inline(always)]
fn prev(j: usize, d: usize) -> usize {
    if j == 0 {
        d - 1
    } else {
        j - 1
    }
}

impl Tri {
    fn load(s: &str) -> Self {
        let (size, rows) = s.split_once(' ').unwrap();
        let mut t = Self {
            n: size.parse().unwrap(),
            rot: [[0; V]; V],
            size: [0; V],
            nbr: [0; V],
        };
        for (i, r) in rows.trim().split(',').enumerate() {
            t.size[i] = r.len() as u8;
            for (j, v) in r.bytes().enumerate() {
                t.rot[i][j] = v - b'a';
                t.nbr[i] |= 1 << (v - b'a')
            }
        }
        t.check();
        t
    }
    fn encode(&self) -> String {
        let lines = (0..self.n)
            .map(|i| {
                self.ring(i)
                    .iter()
                    .map(|x| (*x + b'a') as char)
                    .collect::<String>()
            })
            .collect::<Vec<_>>();
        format!("{} {}", self.n, lines.join(","))
    }
    #[inline(always)]
    fn degree(&self, x: usize) -> usize {
        self.size[x] as usize
    }
    #[inline(always)]
    fn ring(&self, x: usize) -> &[u8] {
        &self.rot[x][..self.degree(x)]
    }
    #[inline(always)]
    fn find(&self, x: usize, y: usize) -> usize {
        self.ring(x).iter().position(|&v| v as usize == y).unwrap()
    }
    fn check(&self) {
        let mut sum = 0;
        for x in 0..self.n {
            let m = self.degree(x);
            assert!(m >= 4);
            sum += m;
            let mut mask = 0u32;
            for j in 0..m {
                let y = self.rot[x][j] as usize;
                let z = self.rot[x][next(j, m)] as usize;
                assert!(x != y && y < self.n && mask & mark(y) == 0);
                mask |= mark(y);
                let r = self.find(y, z);
                assert_eq!(self.rot[y][next(r, self.degree(y))], x as u8)
            }
            assert_eq!(self.nbr[x], mask)
        }
        assert_eq!(sum, 6 * self.n);
    }
    #[inline(always)]
    fn insert(&mut self, x: usize, index: usize, w: usize) {
        let d = self.degree(x);
        self.rot[x].copy_within(index..d, index + 1);
        self.rot[x][index] = w as u8;
        self.nbr[x] |= mark(w);
        self.size[x] += 1
    }
    #[inline(always)]
    fn expand(&self, x: usize, i: usize, len: usize) -> Self {
        let mut h = self.clone();
        let y = h.n;
        h.n += 1;
        let d = self.degree(x);
        let row = self.ring(x);
        let a = row[i] as usize;
        let mut j = i;
        let mut moved = 0;
        h.rot[y][0] = a as u8;
        for pos in 1..len {
            j = next(j, d);
            let w = row[j] as usize;
            moved |= mark(w);
            h.rot[w][self.find(w, x)] = y as u8;
            h.nbr[w] ^= mark(x) | mark(y);
            h.rot[y][pos] = w as u8
        }
        j = next(j, d);
        let b = row[j] as usize;
        h.rot[y][len] = b as u8;
        h.rot[y][len + 1] = x as u8;
        h.size[y] = (len + 2) as u8;
        h.nbr[y] = moved | mark(a) | mark(b) | mark(x);
        h.size[x] = (d - len + 2) as u8;
        h.rot[x][0] = y as u8;
        for p in 1..=d - len + 1 {
            h.rot[x][p] = row[j];
            j = next(j, d)
        }
        h.nbr[x] ^= moved | mark(y);
        h.insert(a, self.find(a, x), y);
        h.insert(b, self.find(b, x) + 1, y);
        h
    }
    fn fill(&self, a: usize, b: usize, c: usize) -> Self {
        let mut h = self.clone();
        let x = h.n;
        let y = x + 1;
        let z = x + 2;
        h.n += 3;
        for (u, v, i, j, k) in [(a, b, x, y, z), (c, a, z, x, y), (b, c, y, z, x)] {
            let pos = self.find(u, v) + 1;
            h.insert(u, pos, j);
            h.insert(u, pos, k);
            h.rot[k][..4].copy_from_slice(&[u as u8, v as u8, i as u8, j as u8]);
            h.size[k] = 4;
            h.nbr[k] = mark(u) | mark(v) | mark(i) | mark(j)
        }
        h
    }
}
#[derive(Clone, Copy)]
struct Root {
    v: u8,
    index: u8,
    plus: bool,
}
const NIL: Root = Root {
    v: 0,
    index: 0,
    plus: false,
};
type Code = [u8; 7 * V];
impl Tri {
    // For fixed direction and root dart, record each link from the
    // parent in breadth-first order. The max-version uses exactly the
    // conventions of the inter-program checksum.
    fn code(&self, t: Root, word: &mut Code, compare: Option<&Code>, max: bool) -> Option<Row> {
        let mut name = [0u8; V];
        let mut queue = [0u8; V];
        let mut parent = [0u8; V];
        let mut same = compare.is_some();
        let mut k = 0;
        let x = t.v as usize;
        let y = self.rot[x][t.index as usize] as usize;
        name[x] = 1;
        queue[0] = x as u8;
        parent[0] = y as u8;
        name[y] = 2;
        queue[1] = y as u8;
        parent[1] = x as u8;
        let mut tail = 2;
        for head in 0..self.n {
            let i = queue[head] as usize;
            let d = self.degree(i);
            let mut pos = self.find(i, parent[head] as usize);
            for a in 0..=d {
                let value = if a == 0 {
                    32 + d as u8
                } else {
                    pos = if t.plus { next(pos, d) } else { prev(pos, d) };
                    let w = self.rot[i][pos] as usize;
                    if name[w] == 0 {
                        name[w] = (tail + 1) as u8;
                        queue[tail] = w as u8;
                        parent[tail] = i as u8;
                        tail += 1;
                    }
                    name[w]
                };
                if same {
                    let b = compare.unwrap()[k];
                    if value != b {
                        if (value > b) != max {
                            return None;
                        }
                        same = false
                    }
                }
                word[k] = value;
                k += 1
            }
        }
        assert_eq!(tail, self.n);
        Some(queue)
    }
    fn signature(&self) -> [u64; 2] {
        let mut key = [0u8; 4];
        let mut best = [0; 7 * V];
        let mut word = best;
        let mut have = false;
        let high = *self.size[..self.n].iter().max().unwrap();
        for v in 0..self.n {
            if self.size[v] != high {
                continue;
            }
            let d = self.degree(v);
            for (i, &u) in self.ring(v).iter().enumerate() {
                for plus in [false, true] {
                    let (p, q) = if plus {
                        (next(i, d), prev(i, d))
                    } else {
                        (prev(i, d), next(i, d))
                    };
                    let k = [
                        high,
                        self.size[u as usize],
                        self.size[self.rot[v][p] as usize],
                        self.size[self.rot[v][q] as usize],
                    ];
                    if k < key {
                        continue;
                    }
                    if k > key {
                        key = k;
                        have = false
                    }
                    if self
                        .code(
                            Root {
                                v: v as u8,
                                index: i as u8,
                                plus,
                            },
                            &mut word,
                            have.then_some(&best),
                            true,
                        )
                        .is_some()
                    {
                        best = word;
                        have = true
                    }
                }
            }
        }
        let mut z = 0x94d049bb133111ebu64;
        let mut h = 0xcbf29ce484222325u64;
        for &a in best.iter().take(7 * self.n) {
            z ^= u64::from(a);
            h ^= u64::from(a);
            h = h.wrapping_mul(1099511628211);
            z = z.rotate_left(13).wrapping_mul(0x9e3779b97f4a7c15);
        }
        [h, z]
    }
}

#[inline(always)]
fn priority(x: u8, y: u8, a: u8, b: u8, permanent: bool) -> u32 {
    // Prefer balanced endpoints, high endpoint degrees and then
    // balanced opposite corners. Degree-four priority is optional
    // when we just want a lower bound that survives increases.
    let q = 3 + u32::from(!permanent && x.min(y) == 4) - u32::from(a == 5) - u32::from(b == 5);
    (q << 20)
        | ((x.min(y) as u32) << 15)
        | ((x.max(y) as u32) << 10)
        | ((a.min(b) as u32) << 5)
        | a.max(b) as u32
}
fn extension_repr(x: usize, y: usize, z: usize, oct: bool) -> [usize; 3] {
    let mut s = [x, y, z];
    if oct {
        s.sort_unstable()
    } else {
        s[..2].sort_unstable()
    }
    s
}
fn least(autos: &[Row], x: usize, y: usize, z: usize, oct: bool) -> bool {
    if autos.is_empty() {
        return true;
    }
    let own = extension_repr(x, y, z, oct);
    !autos
        .iter()
        .any(|p| extension_repr(p[x] as usize, p[y] as usize, p[z] as usize, oct) < own)
}
impl Tri {
    #[inline(always)]
    fn diamond(&self, x: usize, j: usize) -> (usize, usize, usize) {
        let d = self.degree(x);
        let f = self.ring(x);
        (
            f[j] as usize,
            f[prev(j, d)] as usize,
            f[next(j, d)] as usize,
        )
    }
    // None for rejecting a child. On success the nonidentity group
    // elements are returned as permutations of the old vertex labels.
    fn accepted(&self, split: Option<(usize, u32)>, initial: bool) -> Option<Vec<Row>> {
        let mut list = [NIL; 4 * E];
        let mut count = 0usize;
        let mut inside = [false; 4 * E];
        for v in 0..self.n {
            for j in 0..self.degree(v) {
                let (y, a, b) = self.diamond(v, j);
                if initial {
                    for plus in [false, true] {
                        list[count] = Root {
                            v: v as u8,
                            index: j as u8,
                            plus,
                        };
                        inside[count] = true;
                        count += 1
                    }
                    continue;
                }
                let xg = self.size[v];
                let yg = self.size[y];
                let ag = self.size[a];
                let bg = self.size[b];
                if xg <= yg && ag.min(bg) > 4 && (self.nbr[v] & self.nbr[y]).count_ones() == 2 {
                    let (old, target) = split?;
                    let key = priority(xg, yg, ag, bg, false);
                    if key > target {
                        return None;
                    }
                    if key < target {
                        continue;
                    }
                    let yes = v.min(y) == old && v.max(y) + 1 == self.n;
                    if ag <= bg {
                        list[count] = Root {
                            v: v as u8,
                            index: j as u8,
                            plus: false,
                        };
                        inside[count] = yes;
                        count += 1
                    }
                    if bg <= ag {
                        list[count] = Root {
                            v: v as u8,
                            index: j as u8,
                            plus: true,
                        };
                        inside[count] = yes;
                        count += 1
                    }
                }
                if split.is_none() && xg == 4 && yg == 4 {
                    for (plus, h) in [(false, a), (true, b)] {
                        if self.size[h] != 4 {
                            continue;
                        }
                        let other = |x: usize, y: usize, z: usize| {
                            let (_, m, n) = self.diamond(x, self.find(x, y));
                            if m == z {
                                n
                            } else {
                                m
                            }
                        };
                        if self.size[other(v, y, h)]
                            .min(self.size[other(y, h, v)])
                            .min(self.size[other(h, v, y)])
                            < 6
                        {
                            continue;
                        }
                        list[count] = Root {
                            v: v as u8,
                            index: j as u8,
                            plus,
                        };
                        inside[count] = v.min(y).min(h) >= self.n - 3;
                        count += 1
                    }
                }
            }
        }
        assert!(count > 0);
        if count == 1 {
            return if inside[0] { Some(Vec::new()) } else { None };
        }
        let mut best = [0; 7 * V];
        let mut code = best;
        let mut got = false;
        let mut first = [0; V];
        let mut found = false;
        let mut group = Vec::new();
        for i in 0..count {
            let Some(names) = self.code(list[i], &mut code, got.then_some(&best), false) else {
                continue;
            };
            if !got || best != code {
                first = names;
                group.clear();
                best = code;
                found = inside[i];
                got = true;
            } else {
                let mut s = [0; V];
                for j in 0..self.n {
                    s[first[j] as usize] = names[j]
                }
                group.push(s);
                found |= inside[i]
            }
        }
        found.then_some(group)
    }
}
struct Scope {
    // For each vertex store the mandatory diamonds missed by it.
    keep: [u64; V],
    count: usize,
    all: u64,
    top: u32,
    lower: [u32; V],
    mandatory: [u32; E],
}
impl Default for Scope {
    fn default() -> Self {
        Self {
            keep: [0; V],
            count: 0,
            all: 0,
            top: 0,
            lower: [0; V],
            mandatory: [0; E],
        }
    }
}
impl Scope {
    fn scan(t: &Tri) -> Self {
        let mut s = Scope::default();
        let mut chosen = 0;
        let mut rules = [(0u32, 0u32); E];
        let mut len = 0;
        for x in 0..t.n {
            for j in 0..t.degree(x) {
                let (y, a, b) = t.diamond(x, j);
                if x >= y || t.size[a].min(t.size[b]) < 5 || (t.nbr[x] & t.nbr[y]).count_ones() != 2
                {
                    continue;
                }
                let k = priority(t.size[x], t.size[y], t.size[a], t.size[b], true);
                let e = mark(x) | mark(y) | mark(a) | mark(b);
                rules[len] = (e, k);
                len += 1;
                if k > s.top {
                    chosen = e;
                    s.top = k
                }
                if t.size[a].min(t.size[b]) > 5 {
                    for i in [x, y, a, b] {
                        s.keep[i] |= 1 << s.count
                    }
                    s.mandatory[s.count] = e;
                    s.count += 1
                }
            }
        }
        s.all = (1u64 << s.count) - 1;
        for i in 0..t.n {
            s.keep[i] ^= s.all;
            s.lower[i] = if chosen & mark(i) == 0 {
                s.top
            } else {
                rules[..len]
                    .iter()
                    .filter(|r| r.0 & mark(i) == 0)
                    .map(|r| r.1)
                    .max()
                    .unwrap_or(0)
            }
        }
        s
    }
    fn hits(&self, remaining: u64, budget: usize) -> bool {
        if remaining == 0 {
            return true;
        }
        if budget == 0 {
            return false;
        }
        let mut v = self.mandatory[remaining.trailing_zeros() as usize];
        while v != 0 {
            let x = v.trailing_zeros() as usize;
            v &= v - 1;
            let rest = self.keep[x] & remaining;
            if rest == 0 || budget >= 2 && self.hits(rest, budget - 1) {
                return true;
            }
        }
        false
    }
}

// An edge is one bit. row[v] contains the three edges incident with
// v. end[e] contains the two endpoints of e, including parallel cases.
#[inline(always)]
fn take(x: u64) -> u64 {
    x & x.wrapping_neg()
}
#[inline(always)]
fn elt(x: u64) -> usize {
    x.trailing_zeros() as usize
}
type Paint = [u64; 3];
#[derive(Clone)]
struct Triples {
    row: [u64; 2 * V],
    n: usize,
}
struct Match<'a> {
    graph: &'a Triples,
    end: [u64; E],
    all: u64,
}
impl<'a> Match<'a> {
    fn make(graph: &'a Triples) -> Self {
        let m = graph.n * 3 / 2;
        let mut end = [0u64; E];
        for v in 0..graph.n {
            let mut a = graph.row[v];
            assert_eq!(a.count_ones(), 3);
            while a != 0 {
                end[elt(a)] |= 1 << v;
                a &= a - 1
            }
        }
        assert!(end[..m].iter().all(|x| x.count_ones() == 2));
        Self {
            graph,
            end,
            all: (1 << m) - 1,
        }
    }
    fn color(&self, seed: u64) -> Option<Paint> {
        let ret = self.matching((1 << self.graph.n) - 1, self.all, 0, seed);
        if let Some(p) = ret {
            assert_eq!(p[0] | p[1] | p[2], self.all);
            for &a in &self.graph.row[..self.graph.n] {
                assert!(p.into_iter().all(|c| (c & a).count_ones() == 1));
            }
        }
        ret
    }
    fn complement(&self, m: u64) -> Option<Paint> {
        let mut todo = self.all ^ m;
        let mut blue = 0;
        while todo != 0 {
            let mut e = take(todo);
            let start = take(self.end[elt(e)]);
            let mut u = start;
            let mut odd = false;
            loop {
                todo ^= e;
                odd = !odd;
                if odd {
                    blue |= e
                }
                u ^= self.end[elt(e)];
                if u == start {
                    break;
                }
                e = self.graph.row[elt(u)] & todo;
                debug_assert!(e.is_power_of_two());
            }
            if odd {
                return None;
            }
        }
        Some([m, blue, self.all ^ m ^ blue])
    }
    fn matching(&self, free: u64, alive: u64, m: u64, seed: u64) -> Option<Paint> {
        if free == 0 {
            return self.complement(m);
        }
        let mut rest = free;
        let mut choice = 0u64;
        while rest != 0 {
            let z = self.graph.row[elt(rest)] & alive;
            if z == 0 {
                return None;
            }
            if z.is_power_of_two() {
                choice = z;
                break;
            }
            if choice == 0 || choice.count_ones() == 3 {
                choice = z
            }
            rest &= rest - 1;
        }
        let k = (seed as u32) % 3;
        let s = seed.rotate_right(3).wrapping_mul(0x9e3779b97f4a7c15);
        let first = if k == 0 {
            take(choice)
        } else if k == 1 {
            1 << (63 - choice.leading_zeros())
        } else {
            take(choice & (choice - 1))
        };
        let mut edge = if first == 0 { choice } else { first };
        while choice != 0 {
            let pair = self.end[elt(edge)];
            let erase = self.graph.row[elt(pair)] | self.graph.row[elt(pair & (pair - 1))];
            if let Some(p) = self.matching(free ^ pair, alive & !erase, m | edge, s) {
                return Some(p);
            }
            choice ^= edge;
            edge = take(choice)
        }
        None
    }
}
// Extract the sides of a diamond from two face lists in opposite
// directions. The member indices are sides ab, bc, cd, da for the
// diagonal ac. Number the primal edges by decreasing larger endpoint.
#[derive(Clone, Copy, Default)]
struct Site {
    side: [u64; 4],
    p: usize,
    q: usize,
    opposite: u64,
}
struct Drawing {
    edges: [[u64; V]; V],
    cells: [[usize; V]; V],
    pages: [Site; E],
    base: Triples,
}
impl Drawing {
    fn construct(t: &Tri) -> Self {
        let mut g = Self {
            edges: [[0; V]; V],
            cells: [[usize::MAX; V]; V],
            pages: [Site::default(); E],
            base: Triples {
                n: 0,
                row: [0; 2 * V],
            },
        };
        let mut j = 0;
        for u in (0..t.n).rev() {
            for &v in t.ring(u) {
                let v = v as usize;
                if v < u {
                    g.edges[u][v] = 1 << j;
                    g.edges[v][u] = 1 << j;
                    j += 1
                }
            }
        }
        assert_eq!(j, t.n * 3);
        for u in 0..t.n {
            for i in 0..t.degree(u) {
                let (v, _, w) = t.diamond(u, i);
                if v.max(w) > u {
                    continue;
                }
                let r = g.base.n;
                g.base.n += 1;
                g.cells[u][v] = r;
                g.cells[v][w] = r;
                g.cells[w][u] = r;
                g.base.row[r] = g.edges[u][v] | g.edges[v][w] | g.edges[w][u]
            }
        }
        assert_eq!(g.base.n, t.n * 2);
        for a in 0..t.n {
            for i in 0..t.degree(a) {
                let (c, b, d) = t.diamond(a, i);
                if c > a {
                    continue;
                }
                let e = &g.edges;
                g.pages[elt(e[a][c])] = Site {
                    side: [e[a][b], e[b][c], e[c][d], e[d][a]],
                    p: g.cells[c][a],
                    q: g.cells[a][c],
                    opposite: e[b][d],
                };
            }
        }
        g
    }
    fn modify(&self, g: &mut Triples, i: usize, flip: bool) {
        let Site {
            side: [a, b, c, d],
            p,
            q,
            ..
        } = self.pages[i];
        assert_eq!(g.row[p], a | b | (1 << i));
        assert_eq!(g.row[q], c | d | (1 << i));
        let t = if flip { d } else { c };
        g.row[p] = a | t | (1 << i);
        g.row[q] = b | c | d | (1 << i);
        g.row[q] ^= t
    }
    fn expand_five(&self, t: &Tri, y: usize, j: usize) -> Triples {
        let mut g = self.base.clone();
        let v = |k: usize| t.rot[y][(j + k) % 5] as usize;
        let [u, l, d, c, p] = std::array::from_fn(v);
        let spoke = |a: usize| self.edges[y][a];
        let ext = |a: usize| self.cells[y][a];
        let f = 1u64 << (g.n * 3 / 2);
        // Spokes formerly at p,u,l,c,d become bp,bu,au,al,m.
        let [bp, bu, au, al, m] = [p, u, l, c, d].map(spoke);
        let bc = f;
        let ab = f << 1;
        let ad = f << 2;
        g.row[ext(u)] = self.edges[u][l] | au | al;
        g.row[ext(l)] = self.edges[l][d] | al | ad;
        g.row[ext(d)] = ab | bu | au;
        g.row[ext(c)] = self.edges[c][p] | bc | bp;
        g.row[ext(p)] = self.edges[p][u] | bp | bu;
        g.row[g.n] = m | ab | self.edges[d][c];
        g.row[g.n + 1] = m | bc | ad;
        g.n += 2;
        g
    }
}

#[derive(Default)]
struct Evidence {
    maps: u64,
    one: u64,
    two: u64,
    five: u64,
    colors: u64,
    direct: u64,
    miss: u64,
}
impl Evidence {
    fn print(&self) {
        eprintln!(
            "covered={} trials={} pairs={} wheels={} paints={} fallbacks={} hits={}",
            self.maps, self.one, self.two, self.five, self.colors, self.direct, self.miss
        )
    }
    fn check(&mut self, t: &Tri, g: &Triples, kind: &str, a: usize, b: usize) {
        self.direct += 1;
        if Match::make(g).color(0x3fcd08ee381e0861).is_none() {
            self.miss += 1;
            println!("candidate {kind} {a} {b} {}", t.encode());
            io::stdout().flush().unwrap()
        }
    }
    fn test(&mut self, t: &Tri, small: bool) {
        self.maps += 1;
        let d = Drawing::construct(t);
        let graph = Match::make(&d.base);
        let mut remaining = graph.all;
        let mut double = 0;
        let mut five = [0u8; V];
        let mut rim = [[0u64; 5]; V];
        let mut need = 0;
        if small {
            for y in 0..t.n {
                if t.size[y] != 5 {
                    continue;
                }
                five[y] = 31;
                need += 5;
                for i in 0..5 {
                    let a = t.rot[y][i] as usize;
                    let b = t.rot[y][(i + 1) % 5] as usize;
                    rim[y][i] = d.edges[a][b];
                }
            }
            self.five += need as u64
        } else {
            self.one += u64::from(remaining.count_ones());
            // Iterate first over the marked diagonal, then over all edges
            // having its two ends as the vertices across their faces.
            for e in 0..3 * t.n {
                if d.pages[e].opposite == 0 {
                    continue;
                }
                for f in 0..3 * t.n {
                    if d.pages[f].opposite == 1u64 << e {
                        double |= 1u64 << f
                    }
                }
            }
            self.two += u64::from(double.count_ones())
        }
        let mut init = 0x3fcd08ee381e0861u64;
        for _ in 0..10 {
            init = init.rotate_left(7).wrapping_mul(0x5851f42d4c957f2d);
            let Some(c) = graph.color(init) else { break };
            self.colors += 1;
            if small {
                for y in 0..t.n {
                    if five[y] == 0 {
                        continue;
                    }
                    let mask = rim[y].iter().fold(0, |x, b| x | b);
                    for m in c {
                        let q = m & mask;
                        if q.is_power_of_two() {
                            let j = rim[y].iter().position(|x| *x == q).unwrap();
                            let want = 1u8 << ((j + 3) % 5);
                            if five[y] & want != 0 {
                                five[y] ^= want;
                                need -= 1
                            }
                        }
                    }
                }
                if need == 0 {
                    return;
                }
            } else {
                let mut ok = 0;
                for i in 0..3 * t.n {
                    let [_, b, _, a] = d.pages[i].side;
                    let can = c.iter().all(|m| m & (a | b) != (a | b));
                    if can {
                        ok |= 1u64 << i
                    }
                }
                remaining &= !ok;
                let mut q = double & !ok;
                while q != 0 {
                    let f = elt(q);
                    q &= q - 1;
                    if d.pages[f].opposite & ok != 0 {
                        double ^= 1u64 << f
                    }
                }
                if remaining | double == 0 {
                    return;
                }
            }
        }
        if small {
            for y in 0..t.n {
                for j in 0..5 {
                    if five[y] & (1 << j) == 0 {
                        continue;
                    }
                    self.check(t, &d.expand_five(t, y, j), "B", y, t.rot[y][j] as usize);
                }
            }
        } else {
            while remaining != 0 {
                let e = elt(remaining);
                remaining &= remaining - 1;
                let mut h = d.base.clone();
                d.modify(&mut h, e, false);
                self.check(t, &h, "A", e, e)
            }
            while double != 0 {
                let f = elt(double);
                double &= double - 1;
                let e = elt(d.pages[f].opposite);
                let mut h = d.base.clone();
                d.modify(&mut h, f, true);
                d.modify(&mut h, e, false);
                self.check(t, &h, "C", e, f)
            }
        }
    }
}

#[derive(Default)]
struct Generate {
    hi: usize,
    options: usize,
    cut: usize,
    job: usize,
    jobs: usize,
    sequence: usize,
    counts: [u64; V],
    hist: [u64; V],
    sums: [[u64; 2]; 2],
    evidence: Evidence,
}
impl Generate {
    fn grow(&mut self, t: &Tri, group: &[Row], before: usize) {
        let n = t.n;
        let r = self.hi - n;
        if before < self.cut && n >= self.cut {
            self.sequence += 1;
            if (self.sequence - 1) % self.jobs != self.job {
                return;
            }
        }
        let mut bad = 0u32;
        let mut fives = 0;
        for i in 0..n {
            if t.size[i] == 4 {
                bad |= mark(i)
            }
            if t.size[i] == 5 {
                fives += 1
            }
        }
        let b = bad.count_ones() as usize;
        let simple = self.options & 1 != 0;
        if simple {
            t.check()
        }
        if b == 0 {
            self.counts[n] += 1;
            if r == 0 {
                self.hist[fives] += 1;
                if self.options & 2 != 0 {
                    println!("{}", t.encode())
                }
            }
            if r <= 1 {
                if self.options & 16 != 0 {
                    let z = t.signature();
                    let s = &mut self.sums[r];
                    s[0] = s[0].wrapping_add(z[0]);
                    s[1] ^= z[1]
                }
                if self.options & 8 != 0 {
                    t.check();
                    self.evidence.test(t, r == 1)
                }
            }
        }
        if r == 0 {
            return;
        }
        let s = if simple {
            Scope::default()
        } else {
            Scope::scan(t)
        };
        let budget = r + 1 - (b + 1) / 2;
        if b != 0 && budget <= 4 && !s.hits(s.all, budget) {
            return;
        }
        let ok = s.all == 0 || r > 4 || s.hits(s.all, r);
        for center in (0..n).rev() {
            let d = t.degree(center);
            let mut extra = 0;
            let bound = (s.lower[center] >> 20) as usize;
            let lo = b.saturating_sub(2.min((t.nbr[center] & bad).count_ones() as usize));
            let qmin = lo.max((b + bound).saturating_sub(3));
            if qmin > 2 * (r - 1) || !ok && qmin > 0 {
                continue;
            }
            if !ok {
                extra = r
            } else if r <= 4 && s.keep[center] != 0 {
                extra = 1;
                while extra < r && !s.hits(s.keep[center], extra) {
                    extra += 1
                }
                if extra + (qmin + 1) / 2 > r {
                    continue;
                }
            }
            for i in 0..d - 2 {
                for j in i + 2..d {
                    if j - i + 1 == d {
                        continue;
                    }
                    let a = t.rot[center][i] as usize;
                    let c = t.rot[center][j] as usize;
                    let k = j - i;
                    let u = (k + 2) as u8;
                    let v = (d - k + 2) as u8;
                    let q = b + usize::from(u.min(v) == 4)
                        - (bad & (mark(a) | mark(c))).count_ones() as usize;
                    if q > 2 * (r - 1) || q > 0 && extra + (q + 1) / 2 > r {
                        continue;
                    }
                    let target = priority(u, v, t.size[a] + 1, t.size[c] + 1, false);
                    if target < s.lower[center] || !least(group, a, c, center, false) {
                        continue;
                    }
                    let new = t.expand(center, i, k);
                    if let Some(aut) = new.accepted(Some((center, target)), false) {
                        self.grow(&new, &aut, n)
                    }
                }
            }
        }
        if r < 3 {
            return;
        }
        for v in (0..n).rev() {
            if s.lower[v] != 0 {
                continue;
            }
            for i in 0..t.degree(v) {
                let a = t.rot[v][i] as usize;
                let c = t.rot[v][next(i, t.degree(v))] as usize;
                if a.max(c) >= v {
                    continue;
                }
                let q = b + 3 - (bad & (mark(a) | mark(c) | mark(v))).count_ones() as usize;
                if q > 2 * (r - 3) || !least(group, v, a, c, true) {
                    continue;
                }
                let h = t.fill(v, a, c);
                if let Some(aut) = h.accepted(None, false) {
                    self.grow(&h, &aut, n)
                }
            }
        }
    }
}
fn main() {
    let v = Instant::now();
    let mut a = std::env::args()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap());
    let mut iter = Generate {
        hi: a.next().unwrap(),
        options: a.next().unwrap_or(0),
        cut: a.next().unwrap_or(0),
        job: a.next().unwrap_or(0),
        jobs: a.next().unwrap_or(1),
        ..Default::default()
    };
    let end = iter.hi;
    assert!((7..V).contains(&end) && iter.job < iter.jobs);
    if iter.jobs != 1 {
        assert!((1..end).contains(&iter.cut))
    }
    let lines: Vec<_> = io::stdin().lock().lines().map(Result::unwrap).collect();
    for line in lines.iter().rev() {
        let t = Tri::load(line);
        if t.n <= end {
            iter.grow(&t, &t.accepted(None, true).unwrap(), 0)
        }
        if iter.options & 4 != 0 {
            eprintln!("{} {} {:?}", iter.counts[end], iter.sequence, v.elapsed())
        }
    }
    for (i, [s, t]) in iter.sums.iter().enumerate() {
        eprintln!("sig {} {} {}", end - i, s, t)
    }
    iter.evidence.print();
    for n in 7..=end {
        eprintln!("V {n} min5={}", iter.counts[n])
    }
    eprintln!(
        "vertices={end} count={} hist={:?} prefixes={} elapsed={:?}",
        iter.counts[end],
        iter.hist,
        iter.sequence,
        v.elapsed()
    )
}
