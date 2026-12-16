// Dual coloring networks and the one-handle pairing audit.
type Word = [u8; 12];
const KEEP: usize = usize::MAX;
struct Net {
    key: String,
    n: usize,
    vars: usize,
    rows: Vec<[usize; 3]>,
    out: [usize; 8],
}
impl Net {
    fn new(key: &str, n: usize) -> Self {
        Self {
            key: key.into(),
            n,
            vars: n,
            rows: Vec::new(),
            out: [KEEP; 8],
        }
    }
    fn var(&mut self) -> usize {
        let i = self.vars;
        self.vars += 1;
        i
    }
    fn row(&mut self, x: usize, y: usize, z: usize) {
        self.rows.push([x, y, z]);
    }
    fn path(&mut self, start: usize, end: usize, legs: std::ops::Range<usize>) {
        let mut x = start;
        for i in legs.clone() {
            let y = if i + 1 == legs.end { end } else { self.var() };
            self.row(x, i, y);
            x = y;
        }
        assert_eq!(x, end);
    }
    fn check(&self) {
        let mut c = [0; 64];
        for i in 0..self.n {
            c[i] += 1
        }
        if self.key != "base" {
            for i in self.out {
                c[i] += 1
            }
        }
        for row in &self.rows {
            for &i in row {
                c[i] += 1
            }
        }
        assert!(c[..self.vars].iter().all(|x| *x == 2));
    }
    fn contradicts(&self, w: &[u8], base: &[usize]) -> bool {
        let mut fixed = [3; 64];
        fixed[..self.n].copy_from_slice(w);
        self.rec(fixed, base)
    }
    // Values 0,1,2 are the colors and 3 is unknown. Propagate any row
    // with two different known colors. Branch only after propagation.
    fn rec(&self, mut v: [u8; 64], base: &[usize]) -> bool {
        loop {
            let mut changed = false;
            let mut choice = None;
            for &[x, y, z] in &self.rows {
                let mask = (1u8 << v[x]) | (1 << v[y]) | (1 << v[z]);
                let count = usize::from(v[x] < 3) + usize::from(v[y] < 3) + usize::from(v[z] < 3);
                if (mask & 7).count_ones() as usize != count {
                    return false;
                }
                if count == 2 {
                    let u = if v[x] == 3 {
                        x
                    } else if v[y] == 3 {
                        y
                    } else {
                        z
                    };
                    v[u] = (!mask & 7).trailing_zeros() as u8;
                    changed = true;
                }
                if count < 2 {
                    if count == 1 || choice.is_none() {
                        choice = Some((if v[x] == 3 { x } else { y }, mask));
                    }
                }
            }
            if changed {
                continue;
            }
            if let Some((u, mask)) = choice {
                for c in 0..3 {
                    if mask & (1 << c) == 0 {
                        v[u] = c;
                        if self.rec(v, base) {
                            return true;
                        }
                    }
                }
                return false;
            }
            if self.key == "base" {
                return true;
            }
            // The spike wire and other isolated variables can be free.
            if let Some(i) = (0..self.vars).find(|i| v[*i] == 3) {
                for c in 0..3 {
                    v[i] = c;
                    if self.rec(v, base) {
                        return true;
                    }
                }
                return false;
            }
            let t = self.out.map(|i| v[i]);
            return base[index(&t)] != KEEP;
        }
    }
}
fn index(w: &[u8]) -> usize {
    w.iter().fold(0, |a, &b| 3 * a + b as usize)
}

struct Game<'a> {
    rank: &'a [usize],
    level: usize,
    torus: bool,
    dif: [i32; 12],
    active: usize,
    mates: [usize; 12],
    orbit: [i32; 64],
}
impl Game<'_> {
    fn fits(&self) -> bool {
        // Trace all boundary circuits after attaching the untwisted
        // bands of a complete pairing to the marked boundary disk.
        if !self.torus || self.active <= 6 {
            return true;
        }
        let mut mask = (1u32 << self.active) - 1;
        let mut b = 0;
        while mask != 0 {
            let mut i = mask.trailing_zeros() as usize;
            while mask & (1 << i) != 0 {
                mask ^= 1 << i;
                i = (self.mates[i] + 1) % self.active;
            }
            b += 1;
        }
        b + 2 >= 1 + self.active / 2
    }
    fn solve(&mut self, left: u32, len: usize) -> bool {
        if left == 0 {
            return self.fits();
        }
        let x = left.trailing_zeros() as usize;
        let tail = left ^ (1 << x);
        let mut rest = tail;
        'trial: while rest != 0 {
            let y = rest.trailing_zeros() as usize;
            rest ^= 1 << y;
            for u in 0..len {
                let v = self.orbit[u] + self.dif[x] + self.dif[y];
                if self.rank[v as usize] < self.level {
                    continue 'trial;
                }
                self.orbit[len + u] = v;
            }
            self.mates[x] = y;
            self.mates[y] = x;
            if self.solve(tail ^ (1 << y), 2 * len) {
                return true;
            }
        }
        false
    }
    fn can(&mut self, w: &[u8], d: usize) -> bool {
        self.active = 0;
        let mut place = 1;
        for &a in w.iter().rev() {
            if a as usize != d {
                self.dif[self.active] = (3 - d as i32 - 2 * a as i32) * place;
                self.active += 1;
            }
            place *= 3;
        }
        self.orbit[0] = index(w) as i32;
        assert_eq!(self.active % 2, 0);
        self.solve((1 << self.active) - 1, 1)
    }
}
