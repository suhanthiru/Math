// Integer coefficient changes for stationarity and six-root Hessian cuts.
// rustc --edition=2021 -O -C overflow-checks=yes cuts.rs
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};

fn perms(n: usize) -> Vec<Vec<usize>> {
    // Insert the largest element at each possible position.
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in perms(n - 1) {
        for j in 0..n {
            let mut q = p.clone();
            q.insert(j, n - 1);
            out.push(q);
        }
    }
    out
}
fn code(a: usize, b: usize, c: usize) -> usize {
    let mut v = [a, b, c];
    v.sort_unstable();
    let [i, j, k] = v;
    i + j * (j - 1) / 2 + k * (k - 1) * (k - 2) / 6
}
fn positions(order: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    for k in 2..order.len() {
        for j in 1..k {
            for i in 0..j {
                out.push(code(order[i], order[j], order[k]));
            }
        }
    }
    out
}
fn image(h: usize, p: &[usize]) -> usize {
    let mut dst = 0;
    for (j, i) in positions(p).iter().enumerate() {
        dst |= ((h >> j) & 1) << i;
    }
    dst
}
// Precomputed source-bit projections taking a 35-bit mask to another mask.
struct View([Vec<usize>; 3]);
impl View {
    fn new(order: Vec<usize>) -> Self {
        let mut a = [0usize; 36];
        for (i, old) in order.into_iter().enumerate() {
            a[old] |= 1 << i;
        }
        Self(std::array::from_fn(|chunk| {
            let mut row = vec![0; 4096];
            for i in 1usize..4096 {
                row[i] = row[i & (i - 1)] | a[12 * chunk + i.trailing_zeros() as usize];
            }
            row
        }))
    }
    fn get(&self, h: usize) -> usize {
        self.0[0][h & 4095] | self.0[1][(h >> 12) & 4095] | self.0[2][h >> 24]
    }
}
struct Hess {
    // coeffs of p and of the 15 link bits indexed by i+j(j-1)/2
    coeff: [i128; 16],
}
fn main() {
    let mut args = String::new();
    std::io::stdin().read_to_string(&mut args).unwrap();
    let mut inp = args.split_whitespace().map(|x| x.parse::<i64>().unwrap());
    let mut w = [[0i64; 5]; 1024];
    for row in &mut w {
        for x in row {
            *x = inp.next().unwrap();
        }
    }
    for p in perms(5) {
        for h in 0..1024 {
            let hp = image(h, &p);
            for i in 0..5 {
                assert_eq!(w[h][i], w[hp][p[i]]);
            }
        }
    }
    let mut means = [(0i64, 0i64); 32768];
    for j in 0..1024 {
        for b in 0..32 {
            let mut val = 0;
            for i in 0..5 {
                if b >> i & 1 == 1 {
                    val += w[j][i];
                }
            }
            means[j + (b << 10)] = (val, w[j].iter().sum());
        }
    }
    let mut fives = Vec::new();
    for a in 0..7 {
        for b in 0..a {
            let r: Vec<_> = (0..7).filter(|&x| x != a && x != b).collect();
            let mut pos = positions(&r);
            pos.extend(r.iter().map(|&r| code(r, a, b)));
            fives.push(View::new(pos));
        }
    }
    let sixes: Vec<_> = (0..7)
        .map(|a| {
            let mut r: Vec<_> = (0..7).filter(|&x| x != a).collect();
            r.push(a);
            View::new(positions(&r))
        })
        .collect();
    let mut keys = vec![0usize; 1 << 20];
    let mut forms = vec![Hess { coeff: [0; 16] }];
    let all = perms(6);
    for _ in 0..inp.next().unwrap() {
        let h = usize::try_from(inp.next().unwrap()).unwrap();
        assert!(h < 1 << 20);
        let z: [i128; 6] = std::array::from_fn(|_| inp.next().unwrap() as i128);
        let weight = inp.next().unwrap() as i128;
        assert!(weight >= 0);
        let orbit: Vec<_> = all.iter().map(|p| image(h, p)).collect();
        let aut = orbit.iter().filter(|&&t| t == h).count() as i128;
        assert_eq!(720 % aut, 0);
        // For each root mask, average over all isomorphisms FROM h
        // to that mask. Scale this average by 720 for exact arithmetic.
        let factor = weight * (720 / aut);
        for (p, u) in all.iter().zip(orbit) {
            if keys[u] == 0 {
                keys[u] = forms.len();
                forms.push(Hess { coeff: [0; 16] });
            }
            let row = &mut forms[keys[u]].coeff;
            row[15] += factor * z.iter().sum::<i128>().pow(2);
            for i in 0..6 {
                for j in 0..i {
                    let a = p[i].min(p[j]);
                    let b = p[i].max(p[j]);
                    row[a + b * (b - 1) / 2] += 2 * factor * z[i] * z[j];
                }
            }
        }
    }
    assert_eq!(inp.next(), None);
    let mut out = BufWriter::new(File::create("moments.bin").unwrap());
    for line in BufReader::new(File::open("hosts.txt").unwrap()).lines() {
        let h = line
            .unwrap()
            .split_whitespace()
            .next()
            .unwrap()
            .parse::<usize>()
            .unwrap();
        let mut w_b = 0i64;
        let mut w_s = 0i64;
        for proj in &fives {
            let (a, b) = means[proj.get(h)];
            w_b += a;
            w_s += b;
        }
        let mut z_l = 0i128;
        let mut z_s = 0i128;
        for proj in &sixes {
            let m = proj.get(h);
            let key = keys[m & ((1 << 20) - 1)];
            if key == 0 {
                continue;
            }
            let row = &forms[key].coeff;
            z_s += row[15];
            let mut x = m >> 20;
            while x != 0 {
                z_l += row[x.trailing_zeros() as usize];
                x &= x - 1;
            }
        }
        out.write_all(&(h as u64).to_le_bytes()).unwrap();
        out.write_all(&w_b.to_le_bytes()).unwrap();
        out.write_all(&w_s.to_le_bytes()).unwrap();
        out.write_all(&z_l.to_le_bytes()).unwrap();
        out.write_all(&z_s.to_le_bytes()).unwrap();
    }
    out.flush().unwrap();
}
