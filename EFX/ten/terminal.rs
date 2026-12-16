// Search for contradictions to a lexicographically maximal partial allocation.
// Each label 4 in a competitor is a discarded good.
#[derive(Clone, Copy)]
struct Core {
    base: B,
    tags: [i32; 4],
    size: usize,
    pool: usize,
    ordering: usize,
    rule: usize,
}
impl Core {
    fn new(text: &str, policy: usize) -> Self {
        let mut used = 0;
        let mut base = [0; 4];
        for (i, d) in text.bytes().skip(1).take(4).enumerate() {
            let n = d - b'0';
            assert!(n > 0);
            base[i] = ((1usize << n) - 1) << used;
            used += n;
        }
        assert!(used < 10 && base[3] != 0);
        let mut tags = [-1; 4];
        let mut size = 0;
        if text.len() > 5 {
            assert_eq!(text.len(), 10);
            assert_eq!(used, 9);
            for (i, b) in text.bytes().skip(6).enumerate() {
                if b != b'x' {
                    assert_eq!(size, i);
                    tags[i] = (b - b'0') as i32;
                    assert!(tags[i] < base[i].count_ones() as i32);
                    size += 1;
                }
            }
            assert!(tags.iter().filter(|&&t| t > 0).count() >= 2);
        }
        Self {
            base,
            tags,
            size,
            pool: 1024 - (1 << used),
            ordering: policy & 7,
            rule: policy >> 3,
        }
    }
    fn row(&self, j: usize) -> usize {
        if j < self.size && self.tags[j] > 0 {
            (j + self.size - 1) % self.size
        } else if self.ordering < 4 {
            self.ordering
        } else {
            j.min(3)
        }
    }
    fn score(&self, a: B) -> Option<usize> {
        if a.iter().sum::<usize>() == 1023 {
            return None;
        }
        (0..4).find(|&i| a[i] != self.base[i])
    }
    fn require(&self, i: usize, j: usize, a: B) -> bool {
        if a[i] == self.base[i] {
            return false;
        }
        match self.rule {
            0 => i == j,
            1 => j != 0 || i == 0,
            2 => true,
            u => i + 3 != u || (0..4).all(|k| k == i || a[k] == self.base[k]),
        }
    }
}
impl Engine {
    fn priority(&mut self, c: Core) {
        assert_eq!(self.cols.len(), 2);
        for i in 0..4 {
            for j in 0..i {
                let k = self.cols.len() as i32;
                self.cols.push((0, Rel::unit(0)));
                self.precedes[i][j] = k;
                self.precedes[j][i] = -k;
            }
        }
        self.processed = self.cols.len();
        for i in 0..4 {
            for j in 0..4 {
                for h in 0..4 {
                    if i != j && i != h && j != h {
                        self.add(&[
                            -self.precedes[i][j],
                            -self.precedes[j][h],
                            self.precedes[i][h],
                        ])
                    }
                }
            }
            for g in bits(1023 - c.base[i]) {
                let mut cl: Vec<i32> = (0..4)
                    .filter(|&j| j != i)
                    .map(|j| self.precedes[j][i])
                    .collect();
                cl.push(self.lit(i, c.base[i], g));
                self.add(&cl);
            }
        }
    }
    fn force(&mut self, i: usize, x: usize, y: usize) {
        let (a, b) = (x & !y, y & !x);
        if b == 0 {
            return;
        }
        let id = self.idx(i, a, b);
        let op = self.idx(i, b, a);
        if a == 0 || self.table[id] == -1 {
            self.add(&[]);
            return;
        }
        assert!(matches!(self.table[id], 0 | 1), "{i} {x} {y}");
        self.table[id] = 1;
        self.table[op] = -1;
        self.basis[i].push(Rel {
            plus: a,
            minus: b,
            key: 0,
        });
    }
    fn fixed(&mut self, c: Core) {
        let x = c.base;
        for j in 0..=4 {
            let b = if j == 4 { c.pool } else { x[j] };
            let i = c.row(j);
            for g in bits(b) {
                for h in bits(b).filter(|&h| g < h) {
                    self.force(i, g, h);
                }
            }
        }
        for i in 0..4 {
            self.force(i, x[i], c.pool);
            for j in 0..4 {
                if j == i {
                    continue;
                }
                for g in bits(x[j]) {
                    self.force(i, x[i], x[j] - g);
                }
            }
            if i == 0 && c.rule < 2 {
                for g in bits(1023 - x[0]) {
                    self.force(i, x[0], g)
                }
            }
            if x[i].count_ones() >= 2 {
                for g in bits(x[i]) {
                    for h in bits(c.pool) {
                        self.force(i, x[i] - g, h)
                    }
                }
            }
        }
        for j in 0..c.size {
            let p = (j + c.size - 1) % c.size;
            let r = c.tags[j] as usize;
            if r == 0 {
                self.force(p, x[j], x[p]);
                continue;
            }
            let R: usize = bits(x[j]).take(r).sum();
            let T = R + c.pool;
            self.force(p, T, x[p]);
            self.force(j, x[j], T);
            for i in 0..4 {
                if i != j {
                    self.force(i, x[i], x[j])
                }
                let mut z = x[j];
                loop {
                    if (z.count_ones() as usize) < r {
                        self.force(i, x[i], z + c.pool)
                    }
                    if z == 0 {
                        break;
                    }
                    z = (z - 1) & x[j];
                }
            }
        }
    }
    fn old_facts(&mut self, c: Core) {
        // Monotone closure of the forced comparisons against old floors.
        if self.flags & 4096 != 0 {
            for i in 0..4 {
                let a = c.base[i];
                for b in 1..1024 {
                    if b == a {
                        continue;
                    }
                    let y = b & !a;
                    let z = a & !b;
                    if self.basis[i]
                        .iter()
                        .any(|r| r.plus & z == r.plus && r.minus & y == y)
                    {
                        let id = self.idx(i, a, b);
                        let rev = self.idx(i, b, a);
                        if self.table[id] == -1 {
                            self.add(&[])
                        }
                        self.table[id] = 1;
                        self.table[rev] = -1;
                    }
                }
            }
        }
        let x = c.base;
        let envy: [[i32; 4]; 4] = std::array::from_fn(|i| {
            std::array::from_fn(|j| if i == j { -1 } else { self.lit(i, x[j], x[i]) })
        });
        // An envy cycle admits strict improvement by rotation.
        for p in perms() {
            if (0..4).all(|i| p[i] == i) {
                continue;
            }
            let cyc: Vec<_> = (0..4)
                .filter(|&i| p[i] != i)
                .map(|i| -envy[i][p[i]])
                .collect();
            self.add(&cyc);
        }
        for j in 0..4 {
            if x[j].is_power_of_two() {
                let cl: Vec<_> = (0..4).filter(|&i| i != j).map(|i| envy[i][j]).collect();
                self.add(&cl);
            }
            // Reachability represented by the chosen old predecessor of each
            // reached vertex. Require an envious agent outside each such set
            // when adding a free item to j. Also forbid improvement using a
            // safe pair at any reachable vertex.
            for mask in 1usize..16 {
                if mask & (1 << j) == 0 {
                    continue;
                }
                for enc in 0..256usize {
                    let parent: B = std::array::from_fn(|i| (enc >> (2 * i)) & 3);
                    if (0..4).any(|i| {
                        if i == j || mask & (1 << i) == 0 {
                            parent[i] != 0
                        } else {
                            parent[i] == i || mask & (1 << parent[i]) == 0
                        }
                    }) {
                        continue;
                    }
                    if (0..4).filter(|&i| mask & (1 << i) != 0).any(|mut i| {
                        for _ in 0..4 {
                            if i != j {
                                i = parent[i]
                            }
                        }
                        i != j
                    }) {
                        continue;
                    }
                    let path: Vec<_> = (0..4)
                        .filter(|&i| i != j && mask & (1 << i) != 0)
                        .map(|i| -envy[parent[i]][i])
                        .collect();
                    for f in bits(c.pool) {
                        let mut cl = path.clone();
                        for i in 0..4 {
                            if mask & (1 << i) == 0 {
                                cl.push(envy[i][j]);
                                for g in bits(x[j]) {
                                    cl.push(self.lit(i, x[j] - g + f, x[i]));
                                }
                            } else if x[j].count_ones() >= 2 {
                                for g in bits(x[j]) {
                                    let mut bad = path.clone();
                                    bad.push(self.lit(i, x[i], f + g));
                                    self.add(&bad);
                                }
                            }
                        }
                        self.add(&cl);
                    }
                }
            }
        }
        let q = 4 - c.pool.count_ones() as usize;
        for mask in 1usize..16 {
            if mask.count_ones() as usize != q {
                continue;
            }
            for enc in 0..256usize {
                let pred: B = std::array::from_fn(|i| (enc >> (2 * i)) & 3);
                if (0..4).any(|j| {
                    if mask & (1 << j) != 0 {
                        pred[j] == j
                    } else {
                        pred[j] != 0
                    }
                }) {
                    continue;
                }
                let cl: Vec<_> = (0..4)
                    .filter(|&j| mask & (1 << j) != 0)
                    .map(|j| -envy[pred[j]][j])
                    .collect();
                self.add(&cl);
            }
        }
    }
    fn lex_search(
        &mut self,
        need: usize,
        val: &[[i64; M]; 4],
        trim: &[[i64; M]; 4],
        c: Core,
    ) -> usize {
        let mut finder = Finder {
            urgency: self.urgency,
            c,
            val,
            trim,
            quota: need,
            out: Vec::new(),
            seen: &self.used,
            full: false,
        };
        finder.search();
        let n = finder.out.len();
        for a in finder.out {
            self.block(a)
        }
        n
    }
}
struct Finder<'a> {
    urgency: B,
    c: Core,
    val: &'a [[i64; M]; 4],
    trim: &'a [[i64; M]; 4],
    quota: usize,
    out: Vec<B>,
    seen: &'a HashSet<B>,
    full: bool,
}
impl Finder<'_> {
    fn search(&mut self) {
        let x = self.c.base;
        // A first-priority agent can always get a singleton by itself.
        // Those constraints are forced separately.
        for width in 1..=4 {
            for is_full in [false, true] {
                self.full = is_full;
                for mask in 1usize..16 {
                    if mask.count_ones() != width {
                        continue;
                    }
                    let avail = (0..4)
                        .filter(|&i| mask & (1 << i) != 0)
                        .fold(self.c.pool, |m, i| m | x[i]);
                    let fixed = 15 - mask;
                    if (0..4).any(|i| {
                        fixed & (1 << i) != 0
                            && (0..4).any(|j| {
                                fixed & (1 << j) != 0 && self.val[i][x[i]] < self.trim[i][x[j]]
                            })
                    }) {
                        continue;
                    }
                    if self.dfs(mask, avail, x, true) {
                        return;
                    }
                }
            }
        }
    }
    fn dfs(&mut self, mask: usize, avail: usize, a: B, first: bool) -> bool {
        let i = if self.c.rule == 7 {
            (0..4)
                .filter(|&j| mask & (1 << j) != 0)
                .min_by_key(|&j| self.urgency[j])
                .unwrap()
        } else {
            mask.trailing_zeros() as usize
        };
        let next = mask - (1 << i);
        let mut s = avail;
        let x = self.c.base;
        while s != 0 {
            let z = s;
            s = (s - 1) & avail;
            if next == 0 && self.full {
                s = 0;
            }
            if next == 0 && !self.full && z == avail {
                continue;
            }
            let rem = avail - z;
            if z == x[i] || rem.count_ones() < next.count_ones() {
                continue;
            }
            let own = self.val[i][z];
            if !self.full
                && (match self.c.rule {
                    0 | 7 => first,
                    1 => first || a[0] == x[0],
                    2 => true,
                    u => i + 3 != u || (first && next == 0),
                })
                && own <= self.val[i][x[i]]
            {
                continue;
            }
            if (0..4).any(|j| {
                mask & (1 << j) == 0
                    && (self.val[j][a[j]] < self.trim[j][z] || own < self.trim[i][a[j]])
            }) {
                continue;
            }
            let mut q = a;
            q[i] = z;
            if next == 0 {
                if !self.seen.contains(&q) {
                    self.out.push(q);
                    if self.out.len() >= self.quota {
                        return true;
                    }
                }
            } else if self.dfs(next, rem, q, false) {
                return true;
            }
        }
        false
    }
}
