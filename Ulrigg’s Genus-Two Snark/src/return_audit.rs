//! Independent check of the short-return calculation. Face incidence
//! determines the two rows. Colors here are 0,1,2 and the only local
//! rule is that at a dual vertex all three must occur.
//! All ranks are big-endian. The base columns are normalized to first
//! occurrence order only on the first circle.
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Hash, PartialEq, Eq, Debug)]
struct Rim {
    // One entry per vertex. Original core endpoints keep their index.
    v: Vec<(u8, Option<usize>)>,
    // Induced graph on these positions, including boundary edges.
    edges: Vec<u8>,
    excess: u8,
}
impl Rim {
    fn new(n: usize) -> Self {
        let mut x = Self {
            v: (0..n).map(|i| (0, Some(i))).collect(),
            edges: vec![0; n],
            excess: 0,
        };
        x.cycle();
        x
    }
    fn connect(&mut self, i: usize, j: usize) {
        self.edges[i] |= 1 << j;
        self.edges[j] |= 1 << i;
    }
    fn cycle(&mut self) {
        let n = self.v.len();
        for i in 0..n {
            self.connect(i, (i + 1) % n)
        }
    }
    fn can_undo(&self, insert: usize) -> bool {
        let (s, _) = self.v[insert];
        let n = self.v.len();
        let order = |k: usize| {
            let mut u: Vec<u8> = (0..n).map(|i| self.v[(k + i) % n].0).collect();
            let f = u.clone();
            u[1..].reverse();
            u.min(f)
        };
        for (p, &(u, label)) in self.v.iter().enumerate() {
            if u == 1 && s == 2 {
                return false;
            }
            if u != 1 && !(u == 2 && s == 2 && label.is_none() && self.edges[p].count_ones() == 2) {
                continue;
            }
            if order(p).cmp(&order(insert)) == Ordering::Less {
                return false;
            }
        }
        true
    }
    fn grow(&self, k: usize, triangles: u8) -> Option<Self> {
        let m = self.v.len();
        let n = m + usize::from(triangles == 1);
        let next = |i: usize| i + usize::from(n > m && i >= k);
        let mut rim = Rim::new(n);
        rim.excess = self.excess;
        if n == m {
            let d = self.v[k].0 + 2;
            if d < 6 {
                return None;
            }
            rim.excess += d - 6;
            if rim.excess > 4 {
                return None;
            }
        }
        for i in 0..m {
            if next(i) == k {
                continue;
            }
            rim.v[next(i)] = self.v[i];
            for j in 0..i {
                if next(j) != k && self.edges[i] & (1 << j) != 0 {
                    rim.connect(next(i), next(j))
                }
            }
        }
        rim.v[k] = (triangles, None);
        rim.v[(k + n - 1) % n].0 += 1;
        rim.v[(k + 1) % n].0 += 1;
        if rim.can_undo(k) {
            Some(rim)
        } else {
            None
        }
    }
}
#[derive(Clone)]
struct Core {
    code: usize,
    length: [usize; 2],
    advance: Vec<usize>,
    start: [Rim; 2],
    links: BTreeSet<(usize, usize)>,
}
fn cores(p: usize, q: usize, mut f: impl FnMut(Core)) {
    for a in 3..=p {
        for b in 3..=q {
            let n = a + b;
            let mut keys = BTreeSet::new();
            for k in 1usize..1 << n {
                let mut w: Vec<usize> = (0..n).map(|i| (k >> i) & 1).collect();
                if w.iter().sum::<usize>() != a {
                    continue;
                }
                let mut best = k;
                for _ in 0..2 {
                    for _ in 0..n {
                        w.rotate_left(1);
                        best = best.min(w.iter().fold(0, |r, c| r * 2 + c))
                    }
                    w.reverse()
                }
                if best != k || !keys.insert(k) {
                    continue;
                }
                let dims = [a, b];
                let mut pos = [0usize; 2];
                let mut rims = [Rim::new(a), Rim::new(b)];
                let mut links = BTreeSet::new();
                let adv: Vec<_> = w.iter().map(|x| 1 - x).collect();
                for &c in &adv {
                    links.insert((pos[0], pos[1]));
                    for t in 0..2 {
                        rims[t].v[pos[t]].0 += 1
                    }
                    pos[c] = (pos[c] + 1) % dims[c];
                    rims[c].v[pos[c]].0 += 1
                }
                if links.len() != n {
                    continue;
                }
                let mut core = Core {
                    code: k,
                    length: dims,
                    advance: adv,
                    start: rims,
                    links,
                };
                f(core.clone());
                if core.start.iter().all(|s| s.v.iter().all(|t| t.0 == 3)) {
                    // In these two cases the base is a possibly longer cylinder.
                    assert_eq!(a, b);
                    core.links.clear();
                    for k in [0, 1] {
                        core.code = k;
                        f(core.clone())
                    }
                }
            }
        }
    }
}
#[derive(Clone, Copy)]
struct Step {
    at: usize,
    amount: u8,
    to: usize,
}
struct Shapes {
    rows: Vec<Rim>,
    edges: Vec<Vec<Step>>,
    // partial terminal placements (row,offset)
    finals: Vec<(usize, usize)>,
    useful: Vec<bool>,
}
impl Shapes {
    fn build(s: &Rim, n: usize, r: usize) -> Self {
        let mut rows = vec![s.clone()];
        let mut edges = vec![];
        let mut closed = HashMap::from([(s.clone(), 0usize)]);
        let mut finals = vec![];
        while rows.len() > edges.len() {
            let j = edges.len();
            let v = rows[j].clone();
            let b = v.v.len();
            let mut moves = vec![];
            if b == n {
                for p in 0..n {
                    if (r + 1..n).all(|t| v.v[(t + p) % n].0 >= 3) {
                        finals.push((j, p))
                    }
                }
            }
            for amount in [1, 2] {
                if amount == 1 && b == n {
                    continue;
                }
                for at in 0..b {
                    if let Some(next) = v.grow(at, amount) {
                        let to = *closed.entry(next.clone()).or_insert_with(|| {
                            rows.push(next);
                            rows.len() - 1
                        });
                        moves.push(Step { at, amount, to });
                    }
                }
            }
            edges.push(moves);
        }
        let useful = vec![false; rows.len()];
        Shapes {
            rows,
            edges,
            finals,
            useful,
        }
    }
    fn trim(&mut self) -> usize {
        loop {
            let mut more = false;
            for i in (0..self.rows.len()).rev() {
                if !self.useful[i] && self.edges[i].iter().any(|m| self.useful[m.to]) {
                    self.useful[i] = true;
                    more = true;
                }
            }
            if !more {
                break;
            }
        }
        self.useful.iter().copied().filter(|k| *k).count()
    }
}
fn terminal(core: &Core, r: usize, a: &Rim, b: &Rim, x: usize, y: usize) -> bool {
    if a.excess + b.excess > 4 {
        return false;
    }
    let p = a.v.len();
    let q = b.v.len();
    let u = |i: usize| a.v[(x + i) % p].0;
    let v = |i: usize| b.v[(y + i) % q].0;
    // Sum triangle sectors at the four remaining boundary vertices.
    let mut t = Vec::with_capacity(4);
    if p == r {
        t.push(u(0) + v(0) + v(r))
    } else {
        t.push(u(0) + v(0));
        t.push(u(r) + v(r))
    }
    t.extend((r + 1..p).map(u));
    t.extend((r + 1..q).map(v));
    assert_eq!(t.len(), 4);
    let low = t.iter().filter(|&&s| s == 3).count();
    if t.iter().any(|&s| s < 3) || low == 0 || low > 2 {
        return false;
    }
    let mut defect = a.excess + b.excess;
    for i in 1..r {
        let d = u(i) + v(i);
        if d < 6 {
            return false;
        }
        defect += d - 6;
    }
    assert_eq!(defect + t.iter().sum::<u8>(), 18);
    for &(i, j) in &core.links {
        if a.v.iter().any(|w| w.1 == Some(i)) && b.v.iter().any(|w| w.1 == Some(j)) {
            return false;
        }
    }
    true
}

fn power(n: usize) -> usize {
    3usize.pow(n as u32)
}
fn rank(w: &[usize]) -> usize {
    w.iter().fold(0, |x, y| 3 * x + y)
}
fn digits(n: usize, mut z: usize) -> Vec<usize> {
    let mut x = vec![0; n];
    for t in x.iter_mut().rev() {
        *t = z % 3;
        z /= 3
    }
    x
}
fn normalized(n: usize, k: usize) -> bool {
    let w = digits(n, k);
    w[0] == 0 && w.iter().find(|&&t| t != 0).is_none_or(|&t| t == 1)
}
// Assign consecutive internal edges different colors around the dual
// cycle, and read the missing third color at each vertex.
fn follow(adv: &[usize], start: usize, prev: usize, mut cur: [usize; 2], out: &mut [Vec<usize>]) {
    if adv.is_empty() {
        if prev == start {
            out[cur[0]].push(cur[1])
        }
        return;
    }
    let t = adv[0];
    cur[t] *= 3;
    for c in 0..3 {
        if c == prev {
            continue;
        }
        let mut a = cur;
        a[t] += 3 - prev - c;
        follow(&adv[1..], start, c, a, out)
    }
}
type Bits = Vec<u64>;
fn insert(s: &mut [u64], i: usize) {
    s[i / 64] |= 1u64 << (i % 64)
}
fn test(s: &[u64], i: usize) -> bool {
    s[i / 64] & (1u64 << (i % 64)) != 0
}
fn stride(n: usize) -> usize {
    power(n).div_ceil(64)
}
fn start(core: &Core) -> ([Bits; 2], usize) {
    let [a, b] = core.length;
    let mut out = vec![vec![]; power(a)];
    for x in 0..3 {
        follow(&core.advance, x, x, [0, 0], &mut out)
    }
    if core.code < 2 {
        assert!(out.iter().all(|v| !v.is_empty()))
    }
    let representatives: Vec<usize> = (0..power(a)).filter(|&i| normalized(a, i)).collect();
    let rows = representatives.len();
    let mut left = vec![0; rows * stride(a)];
    let mut right = vec![0; rows * stride(b)];
    for (k, &u) in representatives.iter().enumerate() {
        insert(&mut left[k * stride(a)..], u);
        let z = &mut right[k * stride(b)..];
        if core.code == 1 {
            for (v, opts) in out.iter().enumerate() {
                if opts.iter().any(|t| out[u].contains(t)) {
                    insert(z, v)
                }
            }
        } else {
            for &v in &out[u] {
                insert(z, v)
            }
        }
    }
    ([left, right], rows)
}
// Each column is an actual current word. For each possible internal
// color try to extend the affected one or two dual vertices.
struct Operators {
    step: HashMap<(usize, usize, u8), Vec<Vec<usize>>>,
}
impl Operators {
    fn build() -> Self {
        let mut step = HashMap::new();
        for n in 3..=8 {
            for i in 0..n {
                for t in 1..=2 {
                    if t == 1 && n == 8 {
                        continue;
                    }
                    let mut list = vec![];
                    for j in 0..power(n) {
                        let w = digits(n, j);
                        let prev = (i + n - 1) % n;
                        let mut ans = vec![];
                        for color in 0..3 {
                            let mut temp = w.clone();
                            if color == w[prev] {
                                continue;
                            }
                            temp[prev] = 3 - color - w[prev];
                            if t == 1 {
                                temp.insert(i, color)
                            } else {
                                if color == w[i] {
                                    continue;
                                }
                                temp[i] = 3 - color - w[i]
                            }
                            ans.push(rank(&temp))
                        }
                        list.push(ans)
                    }
                    step.insert((n, i, t), list);
                }
            }
        }
        Operators { step }
    }
    fn apply(&self, s: &[u64], n: usize, t: Step) -> Bits {
        let op = &self.step[&(n, t.at, t.amount)];
        let h = stride(n + usize::from(t.amount == 1));
        let mut new = vec![0; s.len() / stride(n) * h];
        for (old, dest) in s.chunks_exact(stride(n)).zip(new.chunks_exact_mut(h)) {
            for (b, &val) in old.iter().enumerate() {
                let mut x = val;
                while x != 0 {
                    let i = b * 64 + x.trailing_zeros() as usize;
                    for &j in &op[i] {
                        insert(dest, j)
                    }
                    x &= x - 1
                }
            }
        }
        new
    }
}
type Templates = Vec<Vec<usize>>;
fn patterns(p: usize, q: usize, r: usize) -> [Templates; 2] {
    let mut out = [vec![vec![]; p], vec![vec![]; q]];
    // Choose the same word on both copies of the return, and a
    // full assignment of the B/C pattern on the four remaining edges.
    for t in 0..power(r) {
        for x in 0..3 {
            for y in 0..3 {
                if x == y {
                    continue;
                }
                for sq in [[x, x, y, y], [x, y, y, x]] {
                    let mut w = digits(r, t);
                    let mut v = w.clone();
                    w.extend_from_slice(&sq[..p - r]);
                    v.extend(sq[p - r..].iter().rev());
                    assert_eq!(v.len(), q);
                    for (j, row) in [&mut w, &mut v].into_iter().enumerate() {
                        for table in &mut out[j] {
                            table.push(rank(row));
                            row.rotate_right(1);
                        }
                    }
                }
            }
        }
    }
    out
}
struct Solutions {
    // Indices of witnesses at each terminal placement.
    words: Vec<Vec<Bits>>,
    total: usize,
}
fn close(
    initial: Bits,
    g: &Shapes,
    ops: &Operators,
    filter: &Templates,
    nrows: usize,
) -> Solutions {
    let mut states = vec![vec![]; g.rows.len()];
    let mut queue = vec![(0, initial)];
    states[0].push(0usize);
    let mut i = 0;
    while i < queue.len() {
        let k = queue[i].0;
        for &t in &g.edges[k] {
            if !g.useful[t.to] {
                continue;
            }
            let u = ops.apply(&queue[i].1, g.rows[k].v.len(), t);
            if states[t.to].iter().any(|&idx| {
                let small = &queue[idx].1;
                assert_eq!(small.len(), u.len());
                u.iter().zip(small).all(|(&a, &b)| a | b == a)
            }) {
                continue;
            }
            states[t.to].push(queue.len());
            queue.push((t.to, u))
        }
        i += 1
    }
    let mut words = vec![vec![]; g.finals.len()];
    let h = stride(filter.len());
    for (i, &(row, ofs)) in g.finals.iter().enumerate() {
        if !g.useful[row] {
            continue;
        }
        assert!(!states[row].is_empty());
        let f = &filter[ofs];
        for &idx in &states[row] {
            let mut code = vec![0; (nrows * f.len()).div_ceil(64)];
            for (j, bits) in queue[idx].1.chunks_exact(h).enumerate() {
                for (k, &c) in f.iter().enumerate() {
                    if test(bits, c) {
                        insert(&mut code, k * nrows + j)
                    }
                }
            }
            words[i].push(code)
        }
    }
    Solutions {
        words,
        total: queue.len(),
    }
}
fn main() {
    let ops = Operators::build();
    println!("r\tj\tleft\tright\tcore\tshapes\tend_pairs\tlive\trelations\ttests\tfailures");
    for r in 1..=4 {
        for p in r.max(3)..=r + 2 {
            let j = p - r;
            let q = r + 4 - j;
            let filter = patterns(p, q, r);
            cores(p, q, |core| {
                let [a, b] = core.length;
                let code = core.code;
                let mut l = Shapes::build(&core.start[0], p, r);
                let mut h = Shapes::build(&core.start[1], q, r);
                let mut pairs = vec![];
                for (i, &(u, x)) in l.finals.iter().enumerate() {
                    for (k, &(v, y)) in h.finals.iter().enumerate() {
                        if terminal(&core, r, &l.rows[u], &h.rows[v], x, y) {
                            l.useful[u] = true;
                            h.useful[v] = true;
                            pairs.push((i, k));
                        }
                    }
                }
                let shapes = l.rows.len() + h.rows.len();
                let mut live = 0;
                let mut total = 0;
                let mut tests = 0usize;
                if !pairs.is_empty() {
                    let ([x, y], nr) = start(&core);
                    live = l.trim() + h.trim();
                    let s = close(x, &l, &ops, &filter[0], nr);
                    let t = close(y, &h, &ops, &filter[1], nr);
                    total = s.total + t.total;
                    for &(i, k) in &pairs {
                        assert!(!s.words[i].is_empty() && !t.words[k].is_empty());
                        for left in &s.words[i] {
                            for right in &t.words[k] {
                                tests += 1;
                                assert!(
                                    left.iter().zip(right).any(|(&c, &d)| c & d != 0),
                                    "unresolved {r} {j} {a} {b} {code} {i} {k}"
                                )
                            }
                        }
                    }
                }
                println!(
                    "{r}\t{j}\t{a}\t{b}\t{code}\t{shapes}\t{}\t{live}\t{total}\t{tests}\t0",
                    pairs.len()
                );
            });
        }
    }
}
