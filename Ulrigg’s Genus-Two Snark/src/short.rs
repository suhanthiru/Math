//! A finite test for an essential return of at most four edges.
//! No bound on the area of the annulus occurs in the loop limits.
//! All colors are actual elements of {1,2,3} in the Klein group.
//! Indices follow the circles in the same direction, irrespective of
//! their opposite induced orientations. Each row has zero-based indices.
use std::collections::HashMap;
const N: usize = 8;
const NONE: u8 = 9;
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct Side {
    // s counts triangles in the sector inside the current annulus.
    // id is the original position on this core circle or NONE.
    // chord is the bitset of neighbors elsewhere on this circle,
    // excluding consecutive neighbors. debt sums the interior excess.
    n: usize,
    s: [u8; N],
    id: [u8; N],
    chord: [u8; N],
    debt: u8,
}
impl Side {
    fn priority(&self, i: usize, j: usize) -> bool {
        // We quotient strips by reflection. Compare rooted sector
        // words in the lesser of the two directions to preserve ties.
        let key = |v: usize| {
            let seq = |step: usize| {
                (0..self.n).fold(0u64, |x, k| {
                    (x << 8) + self.s[(v + k * step) % self.n] as u64
                })
            };
            seq(1).min(seq(self.n - 1))
        };
        key(i) < key(j)
    }
    // Grow the annulus on this circle. In the ear branch put a new
    // vertex in gap i-1,i. Otherwise bury the old vertex in position i.
    // The priority test applies to vertices certainly available to peel.
    fn grow(&self, limit: usize, mut cb: impl FnMut(Side, usize, bool)) {
        let n = self.n;
        for i in 0..n {
            let l = (i + n - 1) % n;
            let r = (i + 1) % n;
            if n < limit {
                let mut v = *self;
                v.n = n + 1;
                v.s[l] += 1;
                v.s[i] += 1;
                v.chord[l] |= 1 << i;
                v.chord[i] |= 1 << l;
                for a in (0..n).rev() {
                    let b = a + usize::from(a >= i);
                    v.id[b] = v.id[a];
                    v.s[b] = v.s[a];
                    let z = v.chord[a];
                    let d = z & ((1u8 << i) - 1);
                    v.chord[b] = d | ((z - d) << 1);
                }
                v.s[i] = 1;
                v.id[i] = NONE;
                v.chord[i] = 0;
                if !(0..v.n).any(|j| v.s[j] == 1 && v.priority(j, i)) {
                    cb(v, i, true)
                }
            }
            if self.s[i] < 4 || self.debt + self.s[i] - 4 > 4 {
                continue;
            }
            let mut v = *self;
            v.debt += self.s[i] - 4;
            v.s[i] = 2;
            v.s[l] += 1;
            v.s[r] += 1;
            v.id[i] = NONE;
            v.chord[i] = 0;
            for a in 0..n {
                v.chord[a] &= !(1 << i)
            }
            if !(0..n).any(|j| {
                v.s[j] == 1 || v.s[j] == 2 && v.id[j] == NONE && v.chord[j] == 0 && v.priority(j, i)
            }) {
                cb(v, i, false)
            }
        }
    }
    fn fits(&self, r: usize, a: usize) -> bool {
        let n = self.n;
        let at = |i: usize| self.s[(i + a) % n] as i32;
        if (r + 1..n).any(|i| at(i) < 3) {
            return false;
        }
        if (r + 1..n).filter(|&i| at(i) == 3).count() > 2 {
            return false;
        }

        true
    }
}
fn init(b: u32, h: usize, n: usize) -> Side {
    let mut u = Side::default();
    u.n = n;
    for i in 0..n {
        u.s[i] = 2;
        u.id[i] = i as u8
    }
    let mut j = 0;
    for i in 0..h {
        if b >> i & 1 == 0 {
            u.s[j % n] += 1
        } else {
            j += 1
        }
    }
    u
}
// Bits are the choices of boundary on a cyclic strip. The orbit
// representative is the least integer over rotations and reflections.
// Special codes 0 and 1 mean the two parities of a flat cylinder.
fn roots(p: usize, q: usize, mut act: impl FnMut(u32, Side, Side)) {
    for n in 3..=p {
        for m in 3..=q {
            let h = n + m;
            let cap = (1 << h) - 1;
            for b in 0u32..1 << h {
                if b.count_ones() != n as u32 {
                    continue;
                }
                let rev = b.reverse_bits() >> (32 - h);
                if [b, rev]
                    .iter()
                    .any(|&z| (0..h).any(|k| (z << k & cap | z >> (h - k)) < b))
                {
                    continue;
                }
                let a = init(b, h, n);
                let d = init(b ^ cap, h, m);
                if a.s.iter().any(|&t| t == 2 + m as u8) {
                    continue;
                }
                act(b, a, d);
            }
            if n == m {
                let a = init(cap / 3, h, n);
                assert!(a.s[..n].iter().all(|&k| k == 3));
                act(0, a, a);
                act(1, a, a)
            }
        }
    }
}

// First close the finite graph of shapes. Discard those that cannot
// reach any terminal pair before allocating transfer relations.
struct Graph {
    vertices: Vec<Side>,
    next: Vec<Vec<(usize, u8, bool)>>,
    ends: Vec<(usize, usize)>,
    mark: Vec<bool>,
}
impl Graph {
    fn build(root: Side, r: usize, p: usize) -> Graph {
        let mut vertices = vec![root];
        let mut seen = HashMap::new();
        seen.insert(root, 0usize);
        let mut s = 0;
        let mut ends = vec![];
        let mut next = vec![];
        while s < vertices.len() {
            let cur = vertices[s];
            if cur.n == p {
                for a in 0..p {
                    if cur.fits(r, a) {
                        ends.push((s, a))
                    }
                }
            }
            let mut nb = vec![];
            cur.grow(p, |v, i, e| {
                let j = *seen.entry(v).or_insert_with(|| {
                    vertices.push(v);
                    vertices.len() - 1
                });
                nb.push((j, i as u8, e))
            });
            next.push(nb);
            s += 1
        }
        Graph {
            vertices,
            next,
            ends,
            mark: vec![false; s],
        }
    }
    fn trim(&mut self) -> usize {
        let mut pred = vec![vec![]; self.vertices.len()];
        for (i, a) in self.next.iter().enumerate() {
            for &(j, _, _) in a {
                pred[j].push(i)
            }
        }
        let mut q: Vec<usize> = (0..self.vertices.len()).filter(|&i| self.mark[i]).collect();
        let mut h = 0;
        while h < q.len() {
            for &i in &pred[q[h]] {
                if !self.mark[i] {
                    self.mark[i] = true;
                    q.push(i)
                }
            }
            h += 1
        }
        for a in &mut self.next {
            a.retain(|&(i, _, _)| self.mark[i])
        }
        h
    }
}
// The two copies of the return consist of the first r edges
// after the specified offsets. When p=r one endpoint occurs
// once in the first circle and twice in the second.
fn fit(r: usize, a: &Side, i: usize, d: &Side, j: usize) -> bool {
    let p = a.n;
    let q = d.n;
    if a.debt + d.debt > 4 {
        return false;
    }
    let f = |u: usize| a.s[(u + i) % p];
    let g = |u: usize| d.s[(u + j) % q];
    if !(1..r).all(|u| f(u) + g(u) >= 6) {
        return false;
    }
    let mut l = 0;
    let mut k = 0;
    let mut put = |t: u8| {
        if t < 3 {
            return false;
        }
        k += t - 2;
        if t == 3 {
            l += 1
        }
        k <= 10 && l <= 2
    };
    if p > r {
        if !put(f(0) + g(0)) || !put(f(r) + g(r)) {
            return false;
        }
    } else if !put(f(0) + g(0) + g(r)) {
        return false;
    }
    for u in r + 1..p {
        if !put(f(u)) {
            return false;
        }
    }
    for u in r + 1..q {
        if !put(g(u)) {
            return false;
        }
    }
    l >= 1
}
type Pair = (usize, usize, usize, usize);
fn glue(b: u32, r: usize, p: usize, q: usize, x: &mut Graph, y: &mut Graph) -> Vec<Pair> {
    let a = x.vertices[0];
    let d = y.vertices[0];
    let mut cross = [0u16; 16];
    let mut s = 0;
    let mut t = 0;
    for u in 0..a.n + d.n {
        cross[s % a.n] |= 1 << (t % d.n);
        if b >> u & 1 == 1 {
            s += 1
        } else {
            t += 1
        }
    }
    let mut ans = vec![];
    let regular = matches!(b, 0 | 1);
    for &(i, xo) in &x.ends {
        let a = x.vertices[i];
        let mask = (0..p).fold(0, |m, k| m | cross[a.id[k] as usize]);
        for &(j, yo) in &y.ends {
            let d = y.vertices[j];

            if !regular && (0..q).any(|k| mask >> d.id[k] & 1 == 1) {
                continue;
            }
            if !fit(r, &a, xo, &d, yo) {
                continue;
            }
            x.mark[i] = true;
            y.mark[j] = true;
            ans.push((i, xo, j, yo))
        }
    }
    ans
}

const LEN: usize = 8;
type Word = [u8; LEN];
fn code(w: &Word) -> usize {
    w.iter()
        .rev()
        .fold(0, |m, &t| m * 3 + t.saturating_sub(1) as usize)
}
fn rotate(w: &Word, n: usize, k: usize) -> Word {
    let mut t = *w;
    t[..n].rotate_right(k);
    t
}
// For a fixed boundary sum, number all words of each length.
// ops[n][2*i+ear][t] lists the old words extending to word t
// after the indicated move. usize::MAX denotes a missing index.
struct Levels {
    words: Vec<Vec<Word>>,
    idx: Vec<Vec<usize>>,
    ops: Vec<Vec<Vec<[usize; 2]>>>,
}
impl Levels {
    fn build(flux: u8) -> Levels {
        let mut s = Levels {
            words: vec![],
            idx: vec![],
            ops: vec![],
        };
        for n in 0..=8 {
            let mut w = vec![];
            let mut idx = vec![];
            for mut k in 0..3usize.pow(n as u32) {
                let mut v = [0; LEN];
                for t in &mut v[..n] {
                    *t = 1 + (k % 3) as u8;
                    k /= 3
                }
                if v.iter().fold(0, |x, y| x ^ y) == flux {
                    idx.push(w.len());
                    w.push(v)
                } else {
                    idx.push(usize::MAX)
                }
            }
            s.idx.push(idx);
            let mut ops = vec![];
            for g in 0..2 * n {
                let mut lines = vec![];
                let i = g / 2;
                let l = (i + n - 1) % n;
                for t in &w {
                    let mut line = [usize::MAX; 2];
                    if g & 1 == 1 {
                        if t[l] != t[i] {
                            let mut v = *t;
                            v[l] ^= t[i];
                            v[i..n].rotate_left(1);
                            v[n - 1] = 0;
                            line[0] = s.idx[n - 1][code(&v)];
                            assert!(line[0] != usize::MAX)
                        }
                    } else if t[l] != t[i] {
                        let mut v = *t;
                        v.swap(l, i);
                        line[0] = s.idx[n][code(&v)];
                    } else {
                        let mut a = 0;
                        for r in 1..4 {
                            if r != t[i] {
                                let mut v = *t;
                                v[l] = r;
                                v[i] = r;
                                line[a] = s.idx[n][code(&v)];
                                a += 1
                            }
                        }
                    }
                    lines.push(line)
                }
                ops.push(lines)
            }
            s.ops.push(ops);
            s.words.push(w);
        }
        s
    }
}
// Boolean relation from current to initial boundary words, with a
// bitset of compatible initial words in each row.
type Rel = Vec<u64>;
fn unit(n: usize) -> Rel {
    let b = n.div_ceil(64);
    let mut v = vec![0u64; b * n];
    for i in 0..n {
        v[i * b + i / 64] |= 1 << (i % 64)
    }
    v
}
fn transform(m: &Rel, b: usize, op: &[[usize; 2]]) -> Rel {
    let mut z = vec![0u64; b * op.len()];
    for (r, &[i, j]) in op.iter().enumerate() {
        if j != usize::MAX {
            for k in 0..b {
                z[r * b + k] = m[i * b + k] | m[j * b + k]
            }
        } else if i != usize::MAX {
            z[r * b..r * b + b].copy_from_slice(&m[i * b..i * b + b]);
        }
    }
    z
}
struct Systems {
    states: Vec<Vec<usize>>,
    list: Vec<[Rel; 2]>,
    parent: Vec<(usize, usize, bool)>,
    block: [usize; 2],
}
// Find a lower bound for every reachable relation by forward
// saturation. Keeping a previous subset is safe by monotonicity.
fn expand(t: &Graph, base: &[Levels; 2]) -> Systems {
    let n = t.vertices[0].n;
    let len = base.each_ref().map(|v| v.words[n].len());
    let block = len.map(|x| x.div_ceil(64));
    let mut states = vec![vec![]; t.vertices.len()];
    states[0].push(0usize);
    let mut list = vec![len.map(unit)];
    let mut parent = vec![(0, 0, false)];
    let mut s = 0;
    let mut todo = vec![0usize];
    while s < todo.len() {
        let i = todo[s];
        for &(j, k, e) in &t.next[i] {
            let m = t.vertices[j].n;
            let y: [Rel; 2] = std::array::from_fn(|z| {
                transform(
                    &list[s][z],
                    block[z],
                    &base[z].ops[m][k as usize * 2 + e as usize],
                )
            });
            if states[j].iter().any(|&h| {
                assert_eq!(list[h].each_ref().map(Vec::len), y.each_ref().map(Vec::len));
                list[h]
                    .iter()
                    .flatten()
                    .zip(y.iter().flatten())
                    .all(|(&u, &v)| u & !v == 0)
            }) {
                continue;
            }
            states[j].push(list.len());
            list.push(y);
            parent.push((s, k as usize, e));
            todo.push(j);
        }
        s += 1
    }
    Systems {
        states,
        list,
        parent,
        block,
    }
}
// Partial sums along a strip must miss at least one label.
// For a straight cylinder use C or C*C^T as a lower bound and
// check that C has no zero row before using the two-row extension.
fn matrix(n: usize, m: usize, b: u32, base: &Levels) -> Vec<u64> {
    let stride = base.words[m].len().div_ceil(64);
    if b <= 1 {
        assert!(n == m);
        let c = matrix(n, n, ((1 << n * 2) - 1) / 3, base);
        let rows = c.len() / stride;
        assert!((0..rows).all(|i| c[i * stride..i * stride + stride].iter().any(|&t| t != 0)));
        if b == 0 {
            return c;
        }
        let mut v = vec![0; c.len()];
        for i in 0..rows {
            for j in 0..rows {
                if (0..stride).any(|k| c[i * stride + k] & c[j * stride + k] != 0) {
                    v[i * stride + j / 64] |= 1 << (j % 64)
                }
            }
        }
        return v;
    }
    let mut out = vec![0; base.words[n].len() * stride];
    for (i, w) in base.words[n].iter().enumerate() {
        for (j, v) in base.words[m].iter().enumerate() {
            let mut s = 0;
            let mut q = 0;
            let mut x = 0u8;
            let mut mask = 1u8;
            for l in 0..n + m {
                if b >> l & 1 == 1 {
                    x ^= w[s];
                    s += 1
                } else {
                    x ^= v[q];
                    q += 1
                }
                mask |= 1 << x;
                if mask == 15 {
                    break;
                }
            }
            if mask != 15 {
                out[i * stride + j / 64] |= 1u64 << (j % 64)
            }
        }
    }
    out
}
// List all pairs that agree across the cut and distinguish
// opposite edges of the four remaining letters.
fn tests(r: usize, p: usize, q: usize, base: &Levels) -> Vec<Vec<(usize, usize)>> {
    let mut out = vec![vec![]; p * q];
    for w in &base.words[p] {
        for v in &base.words[q] {
            if w[..r] != v[..r] {
                continue;
            }
            let a: Vec<u8> = w[r..p]
                .iter()
                .copied()
                .chain(v[r..q].iter().copied().rev())
                .collect();
            if a[0] == a[2] {
                continue;
            }
            for i in 0..p {
                for j in 0..q {
                    let u = base.idx[p][code(&rotate(w, p, i))];
                    let z = base.idx[q][code(&rotate(v, q, j))];
                    out[i * q + j].push((u, z));
                }
            }
        }
    }
    out
}
fn accepts(
    z: usize,
    m: &Rel,
    xs: &Systems,
    x: usize,
    ys: &Systems,
    y: usize,
    list: &[(usize, usize)],
) -> bool {
    let a = xs.block[z];
    let b = ys.block[z];
    let f = &xs.list[x][z];
    let g = &ys.list[y][z];
    for &(i, j) in list {
        if g[j * b..j * b + b].iter().all(|&t| t == 0) {
            continue;
        }
        for u in 0..a {
            let mut mask = f[i * a + u];
            while mask > 0 {
                let v = 64 * u + mask.trailing_zeros() as usize;
                if (0..b).any(|k| m[v * b + k] & g[j * b + k] != 0) {
                    return true;
                }
                mask &= mask - 1;
            }
        }
    }
    false
}
fn trace(t: &Systems, mut x: usize) -> String {
    let mut z = vec![];
    while x != 0 {
        let (v, k, e) = t.parent[x];
        x = v;
        z.push(if e { b'a' + k as u8 } else { b'0' + k as u8 })
    }
    z.reverse();
    String::from_utf8(z).unwrap()
}
fn main() {
    let levels = [Levels::build(0), Levels::build(1)];
    println!("r\tj\tleft\tright\tcore\tshapes\tend_pairs\tlive\trelations\ttests\tfailures");
    for r in 1..=4 {
        for j in 0..=2 {
            let p = r + j;
            let q = r + 4 - j;
            if p < 3 {
                continue;
            }
            let tests0 = levels.each_ref().map(|v| tests(r, p, q, v));
            roots(p, q, |b, a, d| {
                let mut x = Graph::build(a, r, p);
                let mut y = Graph::build(d, r, q);
                let g = glue(b, r, p, q, &mut x, &mut y);
                let shapes = x.vertices.len() + y.vertices.len();
                let mut live = 0;
                let mut count = 0;
                let mut tests = 0u64;
                if !g.is_empty() {
                    live = x.trim() + y.trim();
                    assert!(x.mark[0] && y.mark[0]);
                    let xs = expand(&x, &levels);
                    let ys = expand(&y, &levels);
                    count = xs.list.len() + ys.list.len();
                    let m = levels.each_ref().map(|v| matrix(a.n, d.n, b, v));
                    for &(i, xo, k, yo) in &g {
                        assert!(!xs.states[i].is_empty() && !ys.states[k].is_empty());
                        for &u in &xs.states[i] {
                            for &v in &ys.states[k] {
                                tests += 1;
                                assert!(
                                    (0..2).rev().any(|z| accepts(
                                        z,
                                        &m[z],
                                        &xs,
                                        u,
                                        &ys,
                                        v,
                                        &tests0[z][xo * q + yo]
                                    )),
                                    "unresolved {r} {j} {b} {} {} {} {} [{xo} {yo}]",
                                    a.n,
                                    d.n,
                                    trace(&xs, u),
                                    trace(&ys, v)
                                );
                            }
                        }
                    }
                }
                println!(
                    "{r}\t{j}\t{}\t{}\t{b}\t{shapes}\t{}\t{live}\t{count}\t{tests}\t0",
                    a.n,
                    d.n,
                    g.len()
                );
            });
        }
    }
}
