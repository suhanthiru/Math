//! Independent recurrence for simple disks, with no color data.
//! For each h print h, counts for perimeters 3,...,8 allowing chords,
//! then the octagon count with no chords.
use std::collections::HashMap;
use std::io::{self, Write};
type Num = i128;
type Poly = Vec<Num>;
#[derive(Default)]
struct Disks {
    known: HashMap<u128, Num>,
}
impl Disks {
    // Entries on the boundary are lower bounds on the numbers of
    // triangles incident with those vertices on this side of the rim.
    fn count(&mut self, input: &[u8], h: usize) -> Num {
        let p = input.len();
        if p == 2 {
            return Num::from(h == 0 && input == [0, 0]);
        }
        let mut buf = [0u8; 32];
        let r = &mut buf[..p];
        let mut need = 0;
        for i in 0..p {
            r[i] = input[i].max(1);
            need += r[i] as usize;
        }
        if need > h + 3 * p - 6 {
            return 0;
        }
        if p == 3 && h == 0 {
            return 1;
        }
        // Use the smallest ordered pair of lower bounds at the root.
        let mut pos = 0;
        let mut val = 255;
        for i in 0..p {
            let x = r[i];
            let y = r[(i + 1) % p];
            let key = 8 * x.min(y) + x.max(y);
            if key < val {
                val = key;
                pos = i + 1
            }
        }
        r.rotate_left(pos);
        if r[0] > r[p - 1] {
            r.reverse()
        }
        let mut key = 64 + h as u128;
        for &x in r.iter() {
            key = 8 * key + x as u128
        }
        if let Some(&ans) = self.known.get(&key) {
            return ans;
        }
        r[0] -= 1;
        r[p - 1] -= 1;
        let mut ans = 0;
        // A boundary third vertex. Split the request at that vertex
        // by finite differences on the left count.
        for i in 1..p - 1 {
            let old = r[i];
            for k in 0..=h {
                r[i] = 0;
                let mut avail = self.count(&r[..=i], k);
                for q in 0..old {
                    if avail == 0 {
                        break;
                    }
                    r[i] = q + 1;
                    let next = if q + 1 == old {
                        0
                    } else {
                        self.count(&r[..=i], k)
                    };
                    assert!(avail >= next);
                    if avail != next {
                        r[i] = old - 1 - q;
                        ans += (avail - next) * self.count(&r[i..], h - k);
                    }
                    avail = next
                }
            }
            r[i] = old
        }
        if h > 0 {
            // Expose a new vertex with four further triangle incidences.
            buf[p] = 4;
            let mut add = self.count(&buf[..=p], h - 1);
            // Subtract the cases containing the former root edge. This
            // chord separates a triangle with the new vertex and a p-gon.
            let a = buf[0];
            let b = buf[p - 1];
            for k in 0..h {
                // In particular the triangle must meet the four-incidence
                // requirement, so most k give zero.
                if self.count(&[0, 0, 4], k) == 0 {
                    continue;
                }
                for u in 0..=a {
                    for v in 0..=b {
                        let mut z = self.count(&[u, v, 4], k);
                        if u < a {
                            z -= self.count(&[u + 1, v, 4], k)
                        }
                        if v < b {
                            z -= self.count(&[u, v + 1, 4], k)
                        }
                        if u < a && v < b {
                            z += self.count(&[u + 1, v + 1, 4], k)
                        }
                        assert!(z >= 0);
                        if z > 0 {
                            buf[0] = a - u;
                            buf[p - 1] = b - v;
                            add -= z * self.count(&buf[..p], h - 1 - k);
                        }
                    }
                }
            }
            assert!(add >= 0);
            ans += add
        }
        self.known.insert(key, ans);
        ans
    }
}
fn mul(f: &[Num], g: &[Num]) -> Poly {
    (0..f.len())
        .map(|h| (0..=h).map(|i| f[i] * g[h - i]).sum())
        .collect()
}
fn main() {
    let n = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    assert!((1..=20).contains(&n));
    let mut d = Disks::default();
    let mut plain = vec![vec![0; n + 1]; 9];
    let mut free = plain.clone();
    for p in 3..=8 {
        for h in 0..=n {
            plain[p][h] = d.count(&vec![0; p], h)
        }
        // Inclusion-exclusion over sets of noncrossing chords. Choose
        // the vertices of the cell at side (0,p-1). A gap skips one or
        // more vertices exactly when that cell uses a selected chord.
        for subset in 1usize..1 << (p - 2) {
            let mut cell = vec![0];
            for i in 1..p - 1 {
                if subset & (1 << (i - 1)) != 0 {
                    cell.push(i)
                }
            }
            cell.push(p - 1);
            let mut term = plain[cell.len()].clone();
            let mut sign = 1;
            for edge in cell.windows(2) {
                let gap = edge[1] - edge[0];
                if gap > 1 {
                    term = mul(&term, &free[gap + 1]);
                    sign = -sign
                }
            }
            for (c, x) in free[p].iter_mut().zip(term) {
                *c += sign * x
            }
        }
        assert!(free[p].iter().all(|x| *x >= 0));
        eprintln!("perimeter {p} states {} last {}", d.known.len(), free[p][n])
    }
    let mut out = io::BufWriter::new(io::stdout());
    for h in 0..=n {
        write!(out, "{}", h).unwrap();
        for row in &plain[3..=8] {
            write!(out, " {}", row[h]).unwrap()
        }
        writeln!(out, " {}", free[8][h]).unwrap()
    }
}
