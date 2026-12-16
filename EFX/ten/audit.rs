// An independent replay of the 275 compact proof files. Build with
//     rustc --edition 2021 -O -C overflow-checks=yes audit.rs
// Input consists of one uncompressed compact JSON object per line.
// No external crates. A failed assertion, error or interruption rejects.
//
// This verifier checks the larger inventory directly against every labelled
// predecessor vector, without canonicalizing a cycle or counting substitutions.
// It does not use the Python or Lean encoders or their list of cycle names.
use std::collections::{BTreeSet, HashSet};
use std::io::{self, BufRead};

type Clause = Vec<i32>;
type Four = [usize; 4];
const LIMIT: usize = 5 * 1024 * 1024;

struct Read<'a>(&'a [u8]);
impl<'a> Read<'a> {
    fn eat(&mut self, t: &[u8]) -> bool {
        if let Some(rest) = self.0.strip_prefix(t) {
            self.0 = rest;
            true
        } else {
            false
        }
    }
    fn take(&mut self, t: &[u8]) {
        assert!(self.eat(t), "unexpected token")
    }
    fn string(&mut self) -> &'a str {
        self.take(b"\"");
        let end = self.0.iter().position(|&c| c == b'"').unwrap();
        let w = std::str::from_utf8(&self.0[..end]).unwrap();
        self.0 = &self.0[end + 1..];
        w
    }
    fn num(&mut self) -> i32 {
        let neg = self.eat(b"-");
        let mut x = 0i32;
        assert!(self.0[0].is_ascii_digit());
        if self.0[0] == b'0' {
            assert!(!neg);
            self.0 = &self.0[1..];
            return 0;
        }
        while let Some(&b) = self.0.first() {
            if !b.is_ascii_digit() {
                break;
            }
            x = x
                .checked_mul(10)
                .unwrap()
                .checked_add((b - b'0').into())
                .unwrap();
            self.0 = &self.0[1..];
        }
        if neg {
            -x
        } else {
            x
        }
    }
    fn list(&mut self) -> Vec<i32> {
        self.take(b"[");
        let mut v = Vec::new();
        if !self.eat(b"]") {
            loop {
                v.push(self.num());
                if self.eat(b"]") {
                    break;
                }
                self.take(b",")
            }
        }
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Pattern {
    sizes: Four,
    tags: Vec<usize>,
}
impl Pattern {
    fn new(key: &str) -> Self {
        let k = key.as_bytes();
        assert!(k.len() == 10 && k[0] == b'T' && k[5] == b's');
        let mut sizes = [0; 4];
        let mut tags = Vec::new();
        for j in 0..4 {
            assert!((b'1'..=b'6').contains(&k[1 + j]));
            sizes[j] = (k[1 + j] - b'0').into();
            if k[6 + j] == b'x' {
                continue;
            }
            assert!(tags.len() == j && k[6 + j].is_ascii_digit());
            let r = (k[6 + j] - b'0') as usize;
            assert!(r < sizes[j]);
            tags.push(r);
        }
        let m: usize = sizes.iter().sum();
        assert!(m <= 9 && (tags.len() == 0 || (tags.len() >= 2 && m == 9)));
        Self { sizes, tags }
    }
}

fn permutations() -> Vec<Four> {
    let mut result = Vec::new();
    for i in 0..4 {
        for j in 0..4 {
            for k in 0..4 {
                for l in 0..4 {
                    let p = [i, j, k, l];
                    if (0..4).all(|r| p.contains(&r)) {
                        result.push(p)
                    }
                }
            }
        }
    }
    assert_eq!(result.len(), 24);
    result
}

fn atom(i: usize, u: usize, v: usize) -> i32 {
    // Cancel the common goods. The two constants are 1 and -1.
    let x = u & !v;
    let y = v & !u;
    assert!(i < 4 && x < 1024 && y < 1024);
    if x == 0 {
        return -1;
    }
    if y == 0 {
        return 1;
    }
    let k = (((i + 1) * 1024 + x.max(y)) * 1024 + x.min(y)) as i32;
    if x > y {
        k
    } else {
        -k
    }
}

fn bits(x: usize) -> impl Iterator<Item = usize> {
    (0..10).map(|h| 1 << h).filter(move |g| x & g != 0)
}

fn sort_clause(q: &mut Clause) {
    q.sort_unstable();
    q.dedup();
    for &z in q.iter() {
        let k = z.unsigned_abs() as usize;
        assert!((2..LIMIT).contains(&k));
        assert!(z > 0 || q.binary_search(&-z).is_err(), "tautology");
    }
}

struct Frame {
    x: Four,
    facts: HashSet<Clause>,
    guarded: bool,
}
impl Frame {
    fn new(p: &Pattern, order: i32, rule: i32) -> Self {
        assert!((0..=4).contains(&order) && matches!(rule, 2 | 7));
        let m = p.tags.len();
        assert!(m > 0 || order == 4);
        let mut x = [0; 4];
        let mut lo = 0;
        for j in 0..4 {
            x[j] = ((1 << p.sizes[j]) - 1) << lo;
            lo += p.sizes[j];
        }
        let mut facts = HashSet::new();
        if rule == 7 {
            facts.insert((2..26).collect());
        }
        let mut fact = |v: i32| {
            assert!(v != -1);
            if v != 1 {
                facts.insert(vec![v]);
            }
        };
        for j in 0..4 {
            for i in 0..4 {
                if i == j {
                    continue;
                }
                for g in bits(x[j]) {
                    fact(atom(i, x[i], x[j] ^ g));
                }
            }
            if m == 0 {
                continue;
            }
            let mut observer = if order == 4 { j } else { order as usize };
            if j < m {
                let i = (j + m - 1) % m;
                let r = p.tags[j];
                if r == 0 {
                    fact(atom(i, x[j], x[i]));
                } else {
                    observer = i;
                    let best: usize = bits(x[j]).take(r).sum();
                    fact(atom(i, 512 | best, x[i]));
                    for k in 0..4 {
                        if k != j {
                            fact(atom(k, x[k], x[j]));
                        }
                        // Test all old submasks smaller than r.
                        for mask in 0usize..512 {
                            if (mask & !x[j]) == 0 && (mask.count_ones() as usize) < r {
                                fact(atom(k, x[k], 512 | mask));
                            }
                        }
                    }
                }
            }
            for g in bits(x[j]) {
                for h in bits(x[j]) {
                    if g < h {
                        fact(atom(observer, g, h));
                    }
                }
            }
        }
        Self {
            x,
            facts,
            guarded: rule == 7,
        }
    }

    fn competitor(&self, word: &str, gate: i32, orders: &[Four]) -> Clause {
        let mut y = [0; 5];
        assert!(matches!(word.len(), 10 | 11));
        for (j, c) in word.bytes().take(10).enumerate() {
            assert!((b'0'..=b'4').contains(&c));
            y[(c - b'0') as usize] |= 1usize << j;
        }
        let subset = if word.len() == 10 {
            0
        } else {
            let d = word.as_bytes()[10];
            assert!(matches!(d,b'1'..=b'9'|b'a'..=b'f'));
            (d as char).to_digit(16).unwrap() as usize
        };
        let mut q = Vec::new();
        let diff = (0..4)
            .filter(|&i| self.x[i] != y[i])
            .fold(0usize, |d, i| d | (1 << i));
        assert_eq!(subset & !diff, 0);
        let mut gain = subset;
        if y[4] == 0 {
            assert_eq!(gate, 0);
        } else if gate == 0 {
            assert_ne!(diff, 0);
            gain = diff;
        } else {
            assert!(self.guarded && (2..26).contains(&gate));
            q.push(-gate);
            let first = orders[(gate - 2) as usize]
                .iter()
                .copied()
                .find(|i| diff & (1 << i) != 0)
                .unwrap();
            gain |= 1 << first;
        }
        if y[..4].contains(&0) {
            assert!(gate != 0 && y[4].count_ones() == 9);
        }
        for i in 0..4 {
            if gain & (1 << i) != 0 {
                q.push(atom(i, self.x[i], y[i]));
            }
            let threshold = if subset & (1 << i) != 0 {
                self.x[i]
            } else {
                y[i]
            };
            for j in 0..4 {
                if i == j {
                    continue;
                }
                for g in bits(y[j]) {
                    q.push(atom(i, y[j] ^ g, threshold));
                }
            }
        }
        q.retain(|&l| l != -1);
        q
    }
}

fn arithmetic(q: &[i32], w: &[i32]) {
    assert!(!q.is_empty() && w.len() == q.len());
    let mut coeff = [0i128; 40];
    for (&z, &weight) in q.iter().zip(w) {
        assert!(weight > 0);
        let n = z.unsigned_abs() as usize;
        let b = n % 1024;
        let a = (n / 1024) % 1024;
        let row = n / (1024 * 1024);
        assert!((1..=4).contains(&row) && b != 0 && b < a && a & b == 0);
        let delta = i128::from(weight) * i128::from(z.signum());
        for g in 0..10 {
            let x = &mut coeff[10 * (row - 1) + g];
            if a & (1 << g) != 0 {
                *x = x.checked_add(delta).unwrap();
            }
            if b & (1 << g) != 0 {
                *x = x.checked_sub(delta).unwrap();
            }
        }
    }
    assert!(coeff.iter().all(|x| *x >= 0), "invalid comparison sum");
}

struct Propagator {
    stamp: u32,
    marks: Vec<u32>,
}
impl Propagator {
    fn index(lit: i32) -> usize {
        assert!((2..LIMIT).contains(&(lit.unsigned_abs() as usize)));
        2 * lit.unsigned_abs() as usize + usize::from(lit < 0)
    }
    fn rule(&mut self, q: &[i32], hints: &[i32], db: &[Clause]) {
        self.stamp = self.stamp.checked_add(1).unwrap();
        let now = self.stamp;
        for &z in q {
            self.marks[Self::index(z)] = now;
        }
        assert!(!hints.is_empty());
        for (number, &k) in hints.iter().enumerate() {
            let earlier = &db[usize::try_from(k).unwrap()];
            let mut last = None;
            for &v in earlier {
                if self.marks[Self::index(v)] != now {
                    assert!(last.is_none(), "expected unit or conflict");
                    last = Some(v);
                }
            }
            if number + 1 == hints.len() {
                assert!(last.is_none(), "no conflict");
            } else {
                self.marks[Self::index(-last.expect("missing unit"))] = now;
            }
        }
    }
}

fn proof(raw: &[u8], orders: &[Four], rup: &mut Propagator) -> (Pattern, usize) {
    let mut src = Read(raw);
    src.take(br#"{"case":"#);
    let key = src.string();
    let pattern = Pattern::new(key);
    src.take(br#","order":"#);
    let order = src.num();
    src.take(br#","rule":"#);
    let frame = Frame::new(&pattern, order, src.num());
    src.take(br#","lines":["#);
    let mut db = Vec::new();
    loop {
        src.take(b"[");
        let tag = src.string();
        src.take(b",");
        let mut q = match tag {
            "F" => {
                let mut q = src.list();
                sort_clause(&mut q);
                assert!(frame.facts.contains(&q), "invalid initial clause");
                q
            }
            "M" => {
                let text = src.string();
                src.take(b",");
                frame.competitor(text, src.num(), orders)
            }
            "A" => {
                let q = src.list();
                let w = if src.eat(b",") {
                    src.list()
                } else {
                    vec![1; q.len()]
                };
                arithmetic(&q, &w);
                q
            }
            "R" => {
                let q = src.list();
                src.take(b",");
                rup.rule(&q, &src.list(), &db);
                q
            }
            _ => panic!("invalid record"),
        };
        src.take(b"]");
        sort_clause(&mut q);
        db.push(q);
        if src.eat(b"]}") {
            break;
        }
        src.take(b",");
    }
    assert!(src.0.is_empty() && db.last().unwrap().is_empty());
    println!("PASS {key} {}", db.len());
    (pattern, db.len())
}

fn digits(mut n: usize, bases: Four) -> Four {
    let mut v = [0; 4];
    for i in 0..4 {
        v[i] = n % bases[i];
        n /= bases[i];
    }
    assert_eq!(n, 0);
    v
}

fn coverage(verified: BTreeSet<Pattern>, orders: &[Four]) {
    assert_eq!(verified.len(), 275);
    let mut count = 0;
    for code in 0..6usize.pow(4) {
        let sizes = digits(code, [6; 4]).map(|x| x + 1);
        if sizes.iter().sum::<usize>() > 9 {
            continue;
        }
        // For each checked file list every compatible permutation.
        // Each resulting list of triples is a sufficient set of conditions.
        let mut tests = Vec::new();
        for f in &verified {
            for &p in orders {
                if p.map(|r| sizes[r]) != f.sizes {
                    continue;
                }
                let mut conditions = Vec::new();
                let n = f.tags.len();
                for j in 0..n {
                    conditions.push((p[j], p[(j + n - 1) % n], f.tags[j]));
                }
                tests.push(conditions);
            }
        }
        for k in 0..81 {
            let d = digits(k, [3; 4]);
            let pred: Four = std::array::from_fn(|j| if d[j] < j { d[j] } else { d[j] + 1 });
            for index in 0..sizes.iter().product::<usize>() {
                let r = digits(index, sizes);
                assert!(
                    tests
                        .iter()
                        .any(|c| c.iter().all(|&(j, i, n)| pred[j] == i && r[j] == n)),
                    "uncovered sizes {sizes:?}, predecessors {pred:?}, tags {r:?}"
                );
                count += 1;
            }
        }
    }
    assert_eq!(count, 104247);
    println!("Covered {count} triples of labelled vectors.");
}

fn main() {
    let sample = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [s] if s == "--one" => true,
        _ => panic!("use --one for a single test file or no flags for a complete replay"),
    };
    let orders = permutations();
    let mut all = BTreeSet::new();
    let mut total = 0u64;
    let mut prop = Propagator {
        stamp: 0,
        marks: vec![0; 2 * LIMIT],
    };
    let mut input = io::stdin().lock();
    let mut raw = Vec::new();
    while input.read_until(b'\n', &mut raw).unwrap() != 0 {
        if raw.last() == Some(&b'\n') {
            raw.pop();
        }
        if raw.last() == Some(&b'\r') {
            raw.pop();
        }
        let (p, n) = proof(&raw, &orders, &mut prop);
        assert!(all.insert(p), "duplicate");
        total = total.checked_add(n as u64).unwrap();
        raw.clear();
    }
    if sample {
        assert_eq!(all.len(), 1);
        println!("Single file checked without any coverage test.");
    } else {
        coverage(all, &orders);
        println!("PASS all 275 files and {total} proof records.");
    }
}
