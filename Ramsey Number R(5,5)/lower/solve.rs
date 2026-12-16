include!("orbits.rs");
use std::io::Write;
const MAX: usize = 172;
struct Clause {
    sign: i8,
    vars: Vec<u8>,
}
fn build(
    x: usize,
    y: usize,
    f: usize,
    orbits: &[([usize; 5], usize)],
    limit: usize,
) -> Vec<Clause> {
    let mut cnf = vec![];
    for &(pts, mask) in orbits {
        if (mask & f).count_ones() as usize > limit {
            continue;
        }
        let sign = if mask & x == 0 {
            -1
        } else if mask & y == 0 {
            1
        } else {
            continue;
        };
        let mut vars = vec![];
        for (i, &a) in pts.iter().enumerate() {
            for &b in &pts[..i] {
                let z = bit(a - b);
                if z & f != 0 {
                    vars.push((
                        (f & (z - 1)).count_ones() as usize,
                        if a - b <= 21 { b } else { a },
                    ));
                }
            }
        }
        if vars.len() > limit {
            continue;
        }
        let offset = (pts.iter().sum::<usize>() * 26) % 43;
        for j in 0..43 {
            // Omit the one translate with zero centroid.
            if (offset + j) % 43 == 0 {
                continue;
            }
            let v = vars
                .iter()
                .map(|&(d, a)| (43 * d + (a + j) % 43) as u8)
                .collect();
            cnf.push(Clause { sign, vars: v });
            if mask & (x | y) == 0 {
                cnf.push(Clause {
                    sign: -sign,
                    vars: cnf.last().unwrap().vars.clone(),
                });
            }
        }
    }
    cnf
}
struct Formula {
    cnf: Vec<Clause>,
    watch: Vec<Vec<usize>>,
    weight: [u32; MAX],
}
fn lit(x: u8, y: i8) -> usize {
    2 * x as usize + usize::from(y > 0)
}
impl Formula {
    fn new(cnf: Vec<Clause>) -> Self {
        let mut watch = vec![vec![]; MAX * 2];
        let mut weight = [0; MAX];
        for (i, c) in cnf.iter().enumerate() {
            for &x in &c.vars {
                watch[lit(x, c.sign)].push(i);
                weight[x as usize] += 1u32 << (10 - c.vars.len());
            }
        }
        Self { cnf, watch, weight }
    }
    fn check(&self, t: &mut State, k: usize) -> bool {
        let c = &self.cnf[k];
        let mut last = 255;
        for &v in &c.vars {
            let value = t.v[v as usize];
            if value == -c.sign {
                return true;
            }
            if value == 0 {
                if last != 255 {
                    return true;
                }
                last = v;
            }
        }
        last != 255 && t.assign(last, -c.sign)
    }
    fn propagate(&self, t: &mut State, initial: bool) -> bool {
        if initial {
            for (i, c) in self.cnf.iter().enumerate() {
                if c.vars.len() == 1 && !self.check(t, i) {
                    return false;
                }
            }
        }
        while t.pos < t.end {
            let x = t.stack[t.pos];
            t.pos += 1;
            for &k in &self.watch[lit(x, t.v[x as usize])] {
                if !self.check(t, k) {
                    return false;
                }
            }
        }
        true
    }
    fn dpll(&self, t: &mut State, proof: &mut Vec<u8>, lookahead: bool) -> bool {
        if !self.propagate(t, proof.is_empty()) {
            proof.push(255);
            return true;
        }
        let mut weight = 0;
        let mut pick = 255;
        for (i, &w) in self.weight.iter().enumerate() {
            if lookahead && t.v[i] == 0 && w > 0 {
                let mut score = 1;
                for value in [-1, 1] {
                    let mut temp = t.clone();
                    temp.assign(i as u8, value);
                    if self.propagate(&mut temp, false) {
                        score *= (temp.end - t.end) as u32;
                    } else {
                        score *= 10000;
                    }
                }
                if score > weight {
                    pick = i as u8;
                    weight = score;
                }
            } else if !lookahead && t.v[i] == 0 && w > weight {
                weight = w;
                pick = i as u8;
            }
        }
        if pick == 255 || proof.len() > 500 {
            return false;
        }
        proof.push(pick);
        for v in [-1, 1] {
            let mut child = t.clone();
            assert!(child.assign(pick, v));
            if !self.dpll(&mut child, proof, lookahead) {
                return false;
            }
        }
        true
    }
}
#[derive(Clone)]
struct State {
    v: [i8; MAX],
    stack: [u8; MAX],
    pos: usize,
    end: usize,
}
impl State {
    fn fresh() -> Self {
        Self {
            v: [0; MAX],
            stack: [0; MAX],
            pos: 0,
            end: 0,
        }
    }
    fn assign(&mut self, x: u8, value: i8) -> bool {
        if self.v[x as usize] != 0 {
            return self.v[x as usize] == value;
        }
        self.v[x as usize] = value;
        self.stack[self.end] = x;
        self.end += 1;
        true
    }
}
fn main() {
    let max: usize = 4;
    let mut out = std::io::BufWriter::new(std::fs::File::create("trees.txt").unwrap());
    let (count, strong, orbits) = witness();
    for k in 0..=max {
        let (mut n, mut nf, mut sm, mut total, mut nodes, mut largest) = (0, 0, 0, 0, 0, 0);

        for f in 0usize..N {
            if f.count_ones() as usize != k || (2..=21).any(|a| mul(f, a) < f) {
                continue;
            }
            nf += 1;
            let mask = ALL ^ f;
            let mut x = mask;
            while x > mask / 2 {
                let y = mask ^ x;
                total += 1;
                if count[x] == 0 && count[y] == 0 {
                    n += 1;
                    if (strong[x] | strong[y]) & f == 0 {
                        sm += 1;
                        if sm % 20000 == 0 {
                            println!("k={k} completed {} cases", sm - 1);
                        }

                        let mut proof = vec![];
                        let mut code = None;
                        // Trying a subformula is sound. Every recorded tree must refute its own subformula.
                        for (limit, lookahead) in [(2, false), (3, false), (10, false), (3, true)] {
                            let cnf = build(x, y, f, &orbits, limit);
                            let formula = Formula::new(cnf);
                            proof.clear();
                            if formula.dpll(&mut State::fresh(), &mut proof, lookahead) {
                                code = Some(limit);
                                break;
                            }
                        }
                        let code = code.unwrap_or_else(|| panic!("unproved case f={f} x={x}"));
                        nodes += proof.len();
                        largest = largest.max(proof.len());
                        write!(out, "{f} {x} {code} ").unwrap();
                        for v in proof {
                            write!(out, "{v:02x}").unwrap();
                        }
                        writeln!(out).unwrap();
                    }
                }
                x = (x - 1) & mask;
            }
        }
        println!(
            "k={k} nf={nf} all={total} pass={n} strong-free={sm} nodes={nodes} largest={largest}"
        );
    }
}
