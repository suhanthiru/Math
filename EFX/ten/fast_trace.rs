//! Extract a small explicitly hinted reverse-unit-propagation refutation.
//! Untrusted producer. The shipping checker needs no SAT solver or Rust.
use std::io::{self, BufRead, Write};
const NONE: usize = usize::MAX;
fn idx(x: i32) -> usize {
    2 * x.unsigned_abs() as usize + (x < 0) as usize
}
#[derive(Clone,Copy)]
struct Watch { id: u32, other: i32 }
struct DB {
    cl: Vec<Vec<i32>>,
    watch: Vec<Vec<Watch>>,
    binary: Vec<Vec<Watch>>,
    deleted: Vec<bool>,
    binprop: usize,
    val: Vec<i8>,
    trail: Vec<i32>,
    prop: usize,
    why: Vec<usize>,
    pos: Vec<usize>,
    seen: Vec<usize>,
    clock: usize,
    reasons: Vec<Vec<usize>>,
    orig: usize,
    roots: usize,
}
impl DB {
    fn new(n: usize) -> Self {
        Self {
            cl: Vec::new(),
            watch: vec![vec![]; 2 * n + 2],
            binary: vec![vec![]; 2*n+2],
            deleted: Vec::new(),
            binprop: 0,
            val: vec![0; 2 * n + 2],
            trail: Vec::new(),
            prop: 0,
            why: vec![NONE; n + 1],
            pos: vec![NONE; n + 1],
            seen: vec![0; n + 1],
            clock: 0,
            reasons: Vec::new(),
            orig: 0,
            roots: 0,
        }
    }
    fn set(&mut self, x: i32, reason: usize) {
        let q = idx(x);
        assert_eq!(self.val[q], 0);
        self.val[q] = 1;
        self.val[q ^ 1] = -1;
        self.pos[q / 2] = self.trail.len();
        self.why[q / 2] = reason;
        self.trail.push(x);
    }
    fn revert(&mut self, count: usize) {
        while self.trail.len() > count {
            let x = idx(self.trail.pop().unwrap());
            self.val[x] = 0;
            self.val[x ^ 1] = 0;
            self.why[x / 2] = NONE;
        }
        self.prop = count;
        self.binprop = count;
    }
    fn push(&mut self, mut c: Vec<i32>) -> Option<usize> {
        let id = self.cl.len();
        // Move up to two currently nonfalse literals to the front.
        let mut n = 0;
        for k in 0..c.len() {
            if self.val[idx(c[k])] >= 0 {
                c.swap(k, n);
                n += 1;
                if n == 2 {
                    break;
                }
            }
        }
        self.deleted.push(false);
        if c.len() >= 2 {
            let id = u32::try_from(id).unwrap();
            let adj = if c.len() == 2 { &mut self.binary } else { &mut self.watch };
            adj[idx(c[0])].push(Watch{id,other:c[1]});
            adj[idx(c[1])].push(Watch{id,other:c[0]});
        }
        if n == 1 && self.val[idx(c[0])] == 0 {
            self.set(c[0], id)
        }
        self.cl.push(c);
        (n == 0).then_some(id)
    }
    fn propagate(&mut self) -> Option<usize> {
        while self.prop < self.trail.len() {
            while self.binprop < self.trail.len() {
                let w = idx(-self.trail[self.binprop]);
                self.binprop += 1;
                for k in 0..self.binary[w].len() {
                    let Watch{id,other} = self.binary[w][k];
                    match self.val[idx(other)] {
                        1 => continue,
                        -1 => return Some(id as usize),
                        _ => self.set(other,id as usize),
                    }
                }
            }
            let x = -self.trail[self.prop];
            self.prop += 1;
            let w = idx(x);
            let mut j = 0;
            while j < self.watch[w].len() {
                let Watch{id,other} = self.watch[w][j];
                if self.val[idx(other)] == 1 {
                    j+=1;
                    continue;
                }
                let id=id as usize;
                if self.deleted[id] {
                    self.watch[w].swap_remove(j);
                    continue;
                }
                let c = &mut self.cl[id];
                if c[0] == x {
                    c.swap(0, 1)
                }
                assert_eq!(c[1], x);
                self.watch[w][j].other = c[0];
                if self.val[idx(c[0])] == 1 {
                    j += 1;
                    continue;
                }
                if let Some(t) = (2..c.len()).find(|&t| self.val[idx(c[t])] >= 0) {
                    c.swap(1, t);
                    self.watch[w].swap_remove(j);
                    self.watch[idx(c[1])].push(Watch{id:id as u32,other:c[0]});
                    continue;
                }
                let y = c[0];
                if self.val[idx(y)] < 0 {
                    return Some(id);
                }
                self.set(y, id);
                j += 1;
            }
        }
        None
    }
    fn hint(&mut self, conflict: usize) -> Vec<usize> {
        self.clock += 1;
        let mut pending = vec![conflict];
        let mut chain = Vec::new();
        while let Some(id) = pending.pop() {
            for &x in &self.cl[id] {
                let j = idx(x) / 2;
                if self.val[idx(x)] < 0 && self.why[j] != NONE && self.seen[j] != self.clock {
                    self.seen[j] = self.clock;
                    pending.push(self.why[j]);
                    chain.push((self.pos[j], self.why[j]));
                }
            }
        }
        chain.sort_unstable();
        let mut h: Vec<_> = chain.into_iter().map(|p| p.1).collect();
        h.push(conflict);
        h
    }
    // Compress hints by deriving each persistent root assignment once.
    // This is called after the invariant prefix is fully propagated.
    fn cache_roots(&mut self) {
        for k in self.roots..self.trail.len() {
            let q = self.trail[k];
            let var = idx(q)/2;
            let w = self.why[var];
            if self.cl[w].len() == 1 { continue; }
            let mut hint = Vec::new();
            for &z in &self.cl[w] {
                if z != q {
                    let t = idx(z)/2;
                    assert_eq!(self.val[idx(z)], -1);
                    assert!(self.pos[t] < k);
                    let key = self.why[t];
                    assert_eq!(self.cl[key].as_slice(), &[-z]);
                    hint.push(key);
                }
            }
            hint.push(w);
            self.why[var] = self.cl.len();
            self.reasons.push(hint);
            self.cl.push(vec![q]);
            self.deleted.push(false);
        }
        self.roots = self.trail.len();
    }
    fn derive(&mut self, cl: Vec<i32>) -> bool {
        self.cache_roots();
        let root = self.trail.len();
        for &x in &cl {
            if self.val[idx(x)] == 1 {
                // Satisfied at root, or tautological. Do not need this line.
                self.revert(root);
                return true;
            }
            if self.val[idx(x)] == 0 {
                self.set(-x, NONE)
            }
        }
        let Some(conf) = self.propagate() else {
            self.revert(root);
            return false;
        };
        let hint = self.hint(conf);
        self.revert(root);
        self.reasons.push(hint);
        let r = self.push(cl);
        if let Some(id) = r.or_else(|| self.propagate()) {
            self.finish(id);
        }
        true
    }
    fn finish(&mut self, conflict: usize) -> ! {
        let hints = self.hint(conflict);
        let total = self.cl.len();
        self.reasons.push(hints);
        self.cl.push(Vec::new());
        let mut used = vec![false; total + 1];
        used[total] = true;
        for k in (self.orig..=total).rev() {
            if !used[k] {
                continue;
            }
            for &id in &self.reasons[k - self.orig] {
                assert!(id < k);
                used[id] = true;
            }
        }
        let mut out = io::BufWriter::new(io::stdout().lock());
        for (i, &yes) in used.iter().enumerate() {
            if !yes {
                continue;
            }
            write!(out, "{}", i + 1).unwrap();
            if i >= self.orig {
                for x in &self.cl[i] {
                    write!(out, " {}", x).unwrap()
                }
                write!(out, " 0").unwrap();
                for &id in &self.reasons[i - self.orig] {
                    write!(out, " {}", id + 1).unwrap()
                }
            }
            writeln!(out).unwrap();
        }
        out.flush().unwrap();
        std::process::exit(0)
    }
}
fn main() {
    // Header: number of atoms and number of input clauses. One zero-terminated
    // clause per line, first inputs, then the DRUP additions.
    let start = std::time::Instant::now();
    let mut it = io::BufReader::with_capacity(1<<20,io::stdin().lock()).lines();
    let head: Vec<usize> = it
        .next()
        .unwrap()
        .unwrap()
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect();
    let mut db = DB::new(head[0]);
    db.orig = head[1];
    let mut failed = None;
    for i in 0..db.orig {
        let line = it.next().unwrap().unwrap();
        let mut clause: Vec<i32> = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert_eq!(clause.pop(), Some(0));
        if let Some(id) = db.push(clause) {
            failed = Some(id)
        }
        assert_eq!(i + 1, db.cl.len());
    }
    if let Some(conf) = failed.or_else(|| db.propagate()) {
        db.finish(conf)
    }
    eprintln!("read {} original clauses in {:.2}s",db.orig,start.elapsed().as_secs_f64());
    let mut lemma = std::collections::HashMap::<Vec<i32>,usize>::new();
    let mut counter = 0;
    for (i, line) in it.enumerate() {
        let s = line.unwrap();
        if s.starts_with('c') || s.trim().is_empty() { continue; }
        let del=s.starts_with('d');
        let mut cl: Vec<i32> = s.split_whitespace().skip(del as usize)
            .map(|q| q.parse().unwrap()).collect();
        assert_eq!(cl.pop(), Some(0));
        cl.sort_unstable();
        cl.dedup();
        if del {
            if let Some(id)=lemma.remove(&cl) {
                db.deleted[id]=true;
            }
            continue;
        }
        counter+=1;
        db.cache_roots();
        let id = db.cl.len();
        if !db.derive(cl.clone()) {
            panic!("not RUP at proof line {}", i + 1)
        }
        if db.cl.len()>id && cl.len()>2 {
            lemma.insert(cl,id);
        }
        if counter%5000==0 {
            eprintln!("RUP {} lines {} live {} roots {} in {:.2}s",counter,i+1,lemma.len(),
                       db.trail.len(),start.elapsed().as_secs_f64());
        }
    }
    panic!("empty clause missing")
}
