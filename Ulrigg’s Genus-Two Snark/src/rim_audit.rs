//! Independently evaluate the local exclusions from faces in the
//! dual. The shared module is the same as in the girth-six audit.
use std::collections::BTreeMap;
use std::io::{self, Read};
include!("dual.rs");

fn patch(n: usize, triangles: &[[usize; 3]], hole: [usize; 4]) -> Net {
    let mut net = Net::new("base", n);
    let mut ids = BTreeMap::new();
    let pair = |x: usize, y: usize| (x.min(y), x.max(y));
    for i in 0..n {
        ids.insert(pair(i, (i + 1) % n), i);
    }
    for &[a, b, c] in triangles {
        let [x, y, z] = [pair(a, b), pair(b, c), pair(c, a)]
            .map(|k| *ids.entry(k).or_insert_with(|| net.var()));
        net.row(x, y, z);
    }
    let [a, b, c, d] = hole;
    let [i, j, k, l] = [pair(a, b), pair(b, c), pair(c, d), pair(d, a)].map(|k| ids[&k]);
    let mark = net.var();
    net.row(i, k, mark);
    net.row(j, l, mark);
    net.check();
    net
}

fn ordinary(d: &str) -> Net {
    let n: usize = d.bytes().map(|x| (x - b'0') as usize).sum();
    let mut tri = vec![];
    let mut i = 0;
    for (j, c) in d.bytes().enumerate() {
        tri.push([i, n + (j + 3) % 4, n + j]);
        for _ in b'0'..c {
            tri.push([i, (i + 1) % n, n + j]);
            i = (i + 1) % n
        }
    }
    patch(n, &tri, [n, n + 1, n + 2, n + 3])
}

fn core(s: &str) -> Net {
    match s {
        // Two adjacent fives 6 and 7. Open one of four edges at 6.
        "spoke0" => patch(
            6,
            &[
                [6, 1, 2],
                [6, 2, 3],
                [6, 3, 7],
                [7, 3, 4],
                [7, 4, 5],
                [7, 5, 0],
            ],
            [6, 7, 0, 1],
        ),
        "spoke1" => patch(
            6,
            &[
                [6, 7, 0],
                [6, 2, 3],
                [6, 3, 7],
                [7, 3, 4],
                [7, 4, 5],
                [7, 5, 0],
            ],
            [6, 0, 1, 2],
        ),
        // Keep 7 and replace 6 by the two consecutive rim corners 6 and 8.
        "pentagon" => patch(
            6,
            &[
                [7, 3, 4],
                [7, 4, 5],
                [7, 5, 0],
                [8, 2, 3],
                [8, 3, 7],
                [6, 8, 7],
                [6, 7, 0],
                [6, 0, 1],
            ],
            [6, 8, 2, 1],
        ),
        "fork" => patch(
            8,
            &[
                [8, 0, 1],
                [8, 1, 2],
                [9, 2, 3],
                [9, 3, 4],
                [10, 4, 5],
                [10, 5, 6],
                [11, 6, 7],
                [11, 7, 0],
                [8, 2, 9],
                [9, 4, 10],
                [10, 6, 11],
                [8, 9, 12],
                [9, 10, 12],
                [10, 11, 12],
            ],
            [12, 8, 0, 11],
        ),
        "consecutive" => patch(
            8,
            &[
                [8, 9, 10],
                [8, 10, 7],
                [8, 7, 6],
                [8, 6, 5],
                [8, 5, 4],
                [8, 4, 9],
                [9, 3, 4],
                [10, 0, 7],
                [2, 3, 11],
                [11, 3, 9],
                [11, 9, 12],
                [12, 9, 10],
                [12, 10, 13],
                [13, 10, 0],
                [13, 0, 1],
                [13, 1, 2],
            ],
            [11, 12, 13, 2],
        ),
        "separated" => patch(
            8,
            &[
                [8, 0, 1],
                [8, 1, 2],
                [8, 2, 3],
                [8, 3, 4],
                [6, 7, 9],
                [7, 0, 9],
                [9, 0, 10],
                [10, 0, 8],
                [10, 8, 4],
                [10, 4, 11],
                [11, 4, 5],
                [11, 5, 6],
            ],
            [9, 10, 11, 6],
        ),
        _ => ordinary(s),
    }
}

fn strip(j: usize, k: usize, twice: bool) -> Net {
    let n = if twice { 10 } else { k + 7 };
    let mut a = Net::new("arc", n);
    let mut slot = 0;
    for s in if twice { vec![0, 4] } else { vec![j] } {
        let pos = |v: usize| (s + v + 7) % 8;
        let mut x = a.var();
        a.out[pos(0)] = x;
        for i in 0..k {
            let y = a.var();
            a.path(x, y, slot..slot + 2);
            slot += 2;
            if i + 1 < k {
                let z = a.var();
                x = a.var();
                a.row(y, z, x);
                a.out[pos(i + 1)] = z
            } else {
                a.out[pos(i + 1)] = y
            }
        }
        let run = if twice { 4 } else { 8 };
        for i in k + 1..run {
            a.out[pos(i)] = slot;
            slot += 1
        }
    }
    assert_eq!(slot, n);
    a.check();
    a
}

fn reduced(key: &str, t: &[u8]) {
    // Use the current boundary order at each step. The final fold,
    // if present, needs equal colors. An ear needs unequal colors.
    let moves: &[(usize, bool)] = match key {
        "1122" => &[(2, true)],
        "1212" => &[(1, false), (2, false)],
        "1123" => &[(4, false), (0, true)],
        "1213" => &[(1, false), (2, false), (0, false)],
        "1222" => &[(1, false), (3, true)],
        "1124" => &[(4, false), (0, false), (0, true)],
        "1214" => &[(0, false), (0, false), (0, true)],
        "pentagon" => {
            assert_eq!(t[..3], t[3..]);
            return;
        }
        "separated" | "1313" | "fork" => return,
        _ => panic!("unexpected survivor {key}"),
    };
    let mut w = t.to_vec();
    for &(j, fold) in moves {
        w.rotate_left(j);
        let y = w.remove(1);
        if fold != (w[0] == y) {
            return;
        }
        if fold {
            w.remove(0);
        } else {
            w[0] = 3 - y - w[0];
        }
    }
    assert_eq!(w.len(), 4);
    assert_eq!(w[0], w[2]);
}
fn main() {
    let mut data = String::new();
    io::stdin().read_to_string(&mut data).unwrap();
    let mut tokens = data.split_whitespace();
    let mut base = vec![];
    let keys = [
        "1122",
        "1212",
        "1123",
        "1213",
        "1222",
        "1124",
        "1214",
        "spoke0",
        "spoke1",
        "pentagon",
        "consecutive",
        "separated",
        "atU",
        "1313",
        "both",
        "row5-0",
        "row5-1",
        "fork",
        "fork3-0",
        "fork3-2",
        "fork5-0",
        "fork5-2",
    ];
    for key in keys {
        let net = match key {
            "atU" => strip(0, 1, false),
            "both" => strip(0, 2, true),
            "row5-0" | "fork5-0" => strip(0, 5, false),
            "row5-1" => strip(1, 5, false),
            "fork5-2" => strip(2, 5, false),
            "fork3-0" => strip(0, 3, false),
            "fork3-2" => strip(2, 3, false),
            _ => core(key),
        };
        let rotate = matches!(
            key,
            "spoke0" | "spoke1" | "pentagon" | "consecutive" | "separated" | "fork"
        );
        let n = net.n;
        assert_eq!(tokens.next(), Some(key));
        assert_eq!(tokens.next().unwrap().parse::<usize>().unwrap(), n);
        let mut rank = vec![0; 3usize.pow(n as u32)];
        let mut audit = Vec::new();
        for u in 0..rank.len() {
            let mut value = u;
            let mut w: Word = [0; 12];
            for i in (0..n).rev() {
                w[i] = (value % 3) as u8;
                value /= 3;
            }
            let t = &w[..n];
            if t.iter().fold(0, |r, &x| r ^ (x + 1)) != 0 {
                continue;
            }
            let mut colors = 0;
            let mut canonical = true;
            for &x in t {
                if x > colors {
                    canonical = false;
                    break;
                }
                colors = colors.max(x + 1);
            }
            if !canonical {
                continue;
            }
            let f = tokens.next().unwrap();
            let r = match f {
                "-" => 0,
                "+" => KEEP,
                _ => {
                    let v: usize = f.parse().unwrap();
                    assert!(v > 0 && v < 256);
                    v
                }
            };
            let level = if r == KEEP { KEEP } else { r.div_ceil(3) };
            for a in 0..3 {
                for b in 0..3 {
                    if a == b {
                        continue;
                    }
                    let p = [a, b, 3 - a - b];
                    let j = t.iter().fold(0usize, |q, &z| 3 * q + p[z as usize]);
                    rank[j] = level;
                }
            }
            let mut rot = t.to_vec();
            rot.rotate_left(n / 2);
            let conflict = net.contradicts(t, &base) || (rotate && net.contradicts(&rot, &base));
            assert_eq!(conflict, r == 0, "{key} {:?}", t);
            if r != 0 {
                audit.push((w, r))
            }
        }
        let mut game = Game {
            rank: &rank,
            level: 0,
            torus: n > 8,
            dif: [0; 12],
            active: 0,
            mates: [0; 12],
            orbit: [0; 64],
        };
        for (w, r) in audit {
            if r == KEEP {
                reduced(key, &w[..n]);
                game.level = KEEP;
                for d in 0..3 {
                    assert!(game.can(&w[..n], d))
                }
            } else {
                game.level = r.div_ceil(3);
                assert!(!game.can(&w[..n], (r - 1) % 3), "{key} {:?} {}", w, r);
            }
        }
        if matches!(key, "separated" | "1313" | "fork") {
            base = rank
        }
    }
    assert!(tokens.next().is_none());
    println!("independent dual audit passed for {} tests", keys.len());
}
