// Simple graphs on 1..=30 vertices, internally numbered from 0.
#![allow(dead_code)]
pub const MAX: usize = 30;
pub type Mask = u32;
pub type Edge = (usize, usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Graph {
    pub n: usize,
    pub adj: [Mask; MAX],
}

#[derive(Clone, Copy)]
pub struct Members(pub Mask);
impl Iterator for Members {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let i = self.0.trailing_zeros();
        self.0 &= self.0 - 1;
        Some(i as usize)
    }
}
impl Graph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= MAX);
        Self { n, adj: [0; MAX] }
    }
    pub fn of(n: usize, es: &[Edge]) -> Self {
        let mut g = Self::empty(n);
        for &e in es {
            g.add(e)
        }
        g
    }
    #[inline]
    pub fn add(&mut self, (a, b): Edge) {
        debug_assert!(a < self.n && b < self.n && a != b && self.adj[a] & (1 << b) == 0);
        self.adj[a] |= 1 << b;
        self.adj[b] |= 1 << a
    }
    pub fn members(&self) -> Mask {
        (1 << self.n) - 1
    }
    pub fn edges(&self) -> Vec<Edge> {
        let mut v = Vec::with_capacity(self.n * 3 / 2);
        for i in 0..self.n {
            for j in Members(self.adj[i] & (!0 << (i + 1))) {
                v.push((i, j))
            }
        }
        v
    }
    pub fn from_g6(bytes: &[u8]) -> Self {
        let n = (bytes[0] - 63) as usize;
        assert!(n > 0 && bytes.len() == 1 + (n * (n - 1) / 2).div_ceil(6));
        let mut g = Self::empty(n);
        let mut k = 0;
        for j in 1..n {
            for i in 0..j {
                if (bytes[1 + k / 6] - 63) & (32 >> (k % 6)) != 0 {
                    g.add((i, j))
                }
                k += 1
            }
        }
        g
    }
    pub fn g6(&self) -> String {
        let mut bytes = vec![0; (self.n * (self.n - 1) / 2).div_ceil(6) + 1];
        bytes[0] = self.n as u8;
        for (i, j) in self.edges() {
            let k = j * (j - 1) / 2 + i;
            bytes[1 + k / 6] |= 32 >> (k % 6)
        }
        for x in &mut bytes {
            *x += 63
        }
        String::from_utf8(bytes).unwrap()
    }
    #[inline]
    pub fn nbrs(&self, m: Mask) -> Mask {
        Members(m).fold(0, |a, i| a | self.adj[i])
    }
    pub fn grow(&self, m: Mask) -> Mask {
        m | self.nbrs(m)
    }
    pub fn connected(&self) -> bool {
        let mut old = 0;
        let mut reached = 1;
        while old != reached {
            old = reached;
            reached = self.grow(old)
        }
        reached == self.members()
    }
    pub fn cubic(&self) -> bool {
        (0..self.n).all(|i| self.adj[i].count_ones() == 3)
    }
    pub fn subcubic(&self) -> bool {
        (0..self.n).all(|i| self.adj[i].count_ones() <= 3)
    }
    // An invariant of a rooted graph. Ties are resolved by exact refinement.
    fn layers(&self, r: usize) -> u64 {
        let mut seen = 0;
        let mut cur = 1 << r;
        let mut h = 0u64;
        while cur != 0 {
            let mut next = 0;
            let mut back = 0;
            for x in Members(cur) {
                back += (self.adj[x] & seen).count_ones();
                next |= self.adj[x]
            }
            h = h
                .wrapping_mul(4099)
                .wrapping_add((cur.count_ones() * 64 + back) as u64);
            seen |= cur;
            cur = next & !seen;
        }
        h
    }
    pub fn canon(&self) -> (Self, u64) {
        let mut keys = [(0u64, 0usize); MAX];
        for i in 0..self.n {
            keys[i] = (self.layers(i), i)
        }
        keys[..self.n].sort_unstable();
        let mut cells = [0; MAX];
        let mut k = 0;
        for i in 0..self.n {
            if i == 0 || keys[i].0 != keys[i - 1].0 {
                k += 1
            }
            cells[k - 1] |= 1 << keys[i].1
        }
        self.split(cells, k)
    }
    // Ordered partition refinement by neighbor multiplicities. Individualize
    // all choices in the first smallest nonsingleton cell. Isomorphic roots
    // give isomorphic search trees, and the number of leaves attaining the
    // least adjacency array is the order of the automorphism group.
    fn split(&self, mut cells: [Mask; MAX], mut k: usize) -> (Self, u64) {
        loop {
            let oldk = k;
            for s in 0..oldk {
                if k == self.n {
                    break;
                }
                let mut once = 0;
                let mut twice = 0;
                let mut thrice = 0;
                for v in Members(cells[s]) {
                    let a = self.adj[v];
                    thrice |= twice & a;
                    twice |= once & a;
                    once |= a
                }
                // Split each old cell in place, appending nonempty new cells
                // in a fixed order, preserving equivariance.
                for j in 0..k {
                    let c = cells[j];
                    if c.is_power_of_two() || c & once == 0 {
                        continue;
                    }
                    let mut replaced = false;
                    for m in [thrice, twice & !thrice, once & !twice, !once] {
                        if c & m != 0 {
                            if !replaced {
                                cells[j] = c & m;
                                replaced = true
                            } else {
                                cells[k] = c & m;
                                k += 1
                            }
                        }
                    }
                }
            }
            if k == oldk || k == self.n {
                break;
            }
        }
        if k == self.n {
            let mut g = Self::empty(self.n);
            let mut perm = [0; MAX];
            for i in 0..k {
                perm[cells[i].trailing_zeros() as usize] = 1 << i
            }
            for i in 0..k {
                let v = cells[i].trailing_zeros() as usize;
                g.adj[i] = Members(self.adj[v]).fold(0, |bits, u| bits | perm[u]);
            }
            return (g, 1);
        }
        let j = (0..k)
            .filter(|&i| !cells[i].is_power_of_two())
            .min_by_key(|&i| cells[i].count_ones())
            .unwrap();
        let mut best = Self {
            n: self.n,
            adj: [!0; MAX],
        };
        let mut aut = 0;
        for v in Members(cells[j]) {
            let mut copy = cells;
            copy[j] = 1 << v;
            copy[k] = cells[j] ^ (1 << v);
            let (g, a) = self.split(copy, k + 1);
            if g < best {
                best = g;
                aut = a
            } else if g == best {
                aut += a
            }
        }
        (best, aut)
    }
}

pub fn load(n: usize) -> Vec<Graph> {
    std::fs::read_to_string(format!("results/c{n}.g6"))
        .unwrap()
        .lines()
        .map(|s| Graph::from_g6(s.as_bytes()))
        .collect()
}

// All possible sides of a bridge. The root is 0. Duplicates permitted.
// Emit in a deterministic order, to index the coloring certificates.
pub fn halves(n: usize, f: &mut dyn FnMut(&Graph)) {
    if n < 5 {
        return;
    }
    for c in load(n - 1) {
        let mut base = Graph::empty(n);
        for i in 0..c.n {
            base.adj[i + 1] = c.adj[i] << 1
        }
        for (u, v) in c.edges() {
            let (a, b) = (u + 1, v + 1);
            let mut g = base;
            g.adj[a] ^= 1 << b;
            g.adj[b] ^= 1 << a;
            g.add((0, a));
            g.add((0, b));
            f(&g)
        }
    }
    halves(n - 2, &mut |h| {
        let mut g = *h;
        g.n = n;
        let mut ns = Members(g.adj[0]);
        let a = ns.next().unwrap();
        let b = ns.next().unwrap();
        g.adj[0] = 0;
        g.adj[a] ^= 1;
        g.adj[b] ^= 1;
        for e in [
            (a, n - 1),
            (b, n - 2),
            (n - 2, n - 1),
            (0, n - 1),
            (0, n - 2),
        ] {
            g.add(e)
        }
        f(&g)
    });
    halves(n - 4, &mut |h| {
        let mut g = Graph::empty(n);
        for i in 0..h.n {
            g.adj[i + 4] = h.adj[i] << 4
        }
        for e in [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4)] {
            g.add(e)
        }
        f(&g)
    });
}
