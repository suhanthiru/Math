// A cubic graph is specified by its three edge indices at each vertex.
// For a search plan, expose vertices in a connected order. Propagation
// steps having two old legs come first, before any binary choice.
const ROWS: usize = 2 * N;
type Trio = [u8; 3];
type Paint = [u8; M];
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
        let mut counts = [0; M];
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
        let mut inc = [0u64; M];
        for (i, r) in g.rows[..g.n].iter().enumerate() {
            for &v in r {
                inc[v as usize] |= 1u64 << i
            }
        }
        let mut used = 0u64;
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
                if used & (1u64 << y) != 0 {
                    std::mem::swap(&mut x, &mut y)
                } else if used & (1u64 << z) != 0 {
                    std::mem::swap(&mut x, &mut z)
                }
            }
            if k == 2 {
                if used & (1u64 << y) == 0 {
                    std::mem::swap(&mut y, &mut z)
                } else if used & (1u64 << x) == 0 {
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
                used |= 1u64 << u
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

// Convert triangles to cubic vertices. Each edge i has a pair of rows
// and a four-edge link in cyclic order starting on its first triangle.
type Table = [[u8; N]; N];
#[derive(Clone, Copy, Default)]
struct Link {
    ab: u8,
    bc: u8,
    cd: u8,
    da: u8,
    r: u8,
    s: u8,
    other: u8,
}
struct Dual {
    edge: Table,
    face: Table,
    links: [Link; M],
    tri: Cubic,
}
impl Dual {
    fn new(g: &Map) -> Self {
        let mut z = Dual {
            edge: [[255; N]; N],
            face: [[255; N]; N],
            links: [Link::default(); M],
            tri: Cubic::new(2 * g.n),
        };
        let mut k = 0;
        for a in 0..g.n {
            for b in Bits(g.adj[a] & (!0u32 << (a + 1))) {
                z.edge[a][b] = k;
                z.edge[b][a] = k;
                k += 1;
            }
        }
        assert_eq!(k as usize, 3 * g.n);
        let mut t = 0;
        for a in 0..g.n {
            for b in Bits(g.adj[a] & (!0u32 << (a + 1))) {
                let c = g.l(a, b);
                if c < a {
                    continue;
                }
                z.tri.rows[t as usize] = [z.edge[a][b], z.edge[b][c], z.edge[c][a]];
                z.face[a][b] = t;
                z.face[b][c] = t;
                z.face[c][a] = t;
                t += 1;
            }
        }
        assert_eq!(t as usize, 2 * g.n);
        for a in 0..g.n {
            for c in Bits(g.adj[a] & (!0u32 << (a + 1))) {
                let b = g.l(a, c);
                let d = g.l(c, a);
                z.links[z.edge[a][c] as usize] = Link {
                    ab: z.edge[a][b],
                    bc: z.edge[b][c],
                    cd: z.edge[c][d],
                    da: z.edge[d][a],
                    r: z.face[a][c],
                    s: z.face[c][a],
                    other: z.edge[b][d],
                }
            }
        }
        z
    }
    fn switch(&self, h: &mut Cubic, i: usize, cross: bool) {
        let Link {
            ab,
            bc,
            cd,
            da,
            r,
            s,
            ..
        } = self.links[i];
        h.rows[r as usize] = [ab, if cross { cd } else { da }, i as u8];
        h.rows[s as usize] = [bc, if cross { da } else { cd }, i as u8];
    }
    fn restore(&self, y: usize, v: &[usize]) -> Cubic {
        let mut h = self.tri.clone();
        let f = |i: usize| self.face[y][v[i]] as usize;
        let [cp, pu, ul, ld, dc] = self.rim(v);
        let [bp, bu, au, al, ab] = std::array::from_fn(|i| self.edge[y][v[i]]);
        let bc = (3 * h.n / 2) as u8;
        let ad = bc + 1;
        let m = bc + 2;
        h.rows[f(0)] = [cp, bp, bc];
        h.rows[f(1)] = [pu, bp, bu];
        h.rows[f(2)] = [bu, au, ab];
        h.rows[f(3)] = [ul, au, al];
        h.rows[f(4)] = [ld, al, ad];
        h.rows[h.n] = [ab, dc, m];
        h.rows[h.n + 1] = [bc, ad, m];
        h.n += 2;
        h
    }
    fn rim(&self, v: &[usize]) -> [u8; 5] {
        std::array::from_fn(|i| self.edge[v[i]][v[(i + 1) % 5]])
    }
}
#[derive(Default)]
struct Totals {
    count: u64,
    trials: u64,
    pairs: u64,
    wheels: u64,
    paints: u64,
    fallbacks: u64,
    hits: u64,
}
impl Totals {
    fn finish(&mut self, g: &Map, t: &Cubic, tag: (char, usize, usize)) {
        self.fallbacks += 1;
        let mut p = [0; M];
        if Plan::new(t).attempt(0, &mut p) {
            t.check(&p)
        } else {
            self.hits += 1;
            println!("candidate {} {} {} {}", tag.0, tag.1, tag.2, g.dump());
            io::stdout().flush().unwrap();
        }
    }
    fn process(&mut self, g: &Map, penultimate: bool) {
        self.count += 1;
        let dual = Dual::new(g);
        let tri = &dual.tri;
        let plan = Plan::new(tri);
        let m = 3 * g.n;
        let mut left = (1u64 << m) - 1;
        let mut pairs = [(0usize, 0usize); M];
        let mut k = 0;
        let mut rims = [[0u8; 5]; N];
        let mut pending = [31u8; N];
        let mut total = 0;
        if penultimate {
            for y in Bits(g.five) {
                rims[y] = dual.rim(&g.cycle(y));
                total += 5
            }
            self.wheels += total as u64
        } else {
            self.trials += m as u64;
            for f in 0..m {
                let e = dual.links[f].other as usize;
                if e != 255 && dual.links[e].other != 255 {
                    pairs[k] = (e, f);
                    k += 1
                }
            }
            self.pairs += k as u64
        }
        let mut seed = 0u32;
        let mut p = [0; M];
        for _ in 0..12 {
            if !plan.attempt(seed, &mut p) {
                break;
            }
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            self.paints += 1;
            tri.check(&p);
            if penultimate {
                for y in Bits(g.five) {
                    if pending[y] == 0 {
                        continue;
                    }
                    let mut hist = [0u8; 4];
                    let q = rims[y].map(|a| p[a as usize] as usize);
                    for x in q {
                        hist[x] += 1
                    }
                    for i in 0..5 {
                        if pending[y] & (1 << i) != 0 && hist[q[i]] == 1 {
                            pending[y] ^= 1 << i;
                            total -= 1
                        }
                    }
                }
                if total == 0 {
                    return;
                }
            } else {
                let mut good = 0u64;
                for (i, d) in dual.links[..m].iter().enumerate() {
                    good |= u64::from(p[d.ab as usize] != p[d.cd as usize]) << i
                }
                left &= !good;
                let mut j = 0;
                for i in 0..k {
                    let (e, f) = pairs[i];
                    if good & (1u64 << e) == 0 || good & (1u64 << f) != 0 {
                        pairs[j] = (e, f);
                        j += 1
                    }
                }
                k = j;
                if left == 0 && k == 0 {
                    return;
                }
            }
        }
        if penultimate {
            for y in Bits(g.five) {
                if pending[y] == 0 {
                    continue;
                }
                let mut v = g.cycle(y);
                for i in 0..5 {
                    if pending[y] & (1 << ((i + 4) % 5)) != 0 {
                        let h = dual.restore(y, &v);
                        self.finish(g, &h, ('B', y, v[2]));
                    }
                    v[..5].rotate_left(1)
                }
            }
        } else {
            while left != 0 {
                let e = left.trailing_zeros() as usize;
                left &= left - 1;
                let mut h = tri.clone();
                dual.switch(&mut h, e, true);
                self.finish(g, &h, ('A', e, e))
            }
            for &(e, f) in &pairs[..k] {
                let mut h = tri.clone();
                dual.switch(&mut h, e, true);
                dual.switch(&mut h, f, false);
                self.finish(g, &h, ('C', e, f))
            }
        }
    }
}
