const N: usize = 1 << 21;
const ALL: usize = N - 1;
fn bit(z: usize) -> usize {
    1 << (z.min(43 - z) - 1)
}
fn witness() -> (Vec<u32>, Vec<usize>, Vec<([usize; 5], usize)>) {
    let mut orbits = vec![];
    let mut count = vec![0u32; N];
    let mut once = vec![0usize; N];
    let mut twice = vec![0usize; N];
    for i in 1..43 {
        for j in i + 1..43 {
            for k in j + 1..43 {
                for l in k + 1..43 {
                    let gaps = [i, j - i, k - j, l - k, 43 - l];
                    if (1..5).any(|z| gaps.iter().cycle().skip(z).take(5).lt(gaps.iter())) {
                        continue;
                    }
                    let (mut mask, mut repeated) = (0usize, 0usize);
                    for d in [i, j, k, l, j - i, k - i, l - i, k - j, l - j, l - k] {
                        let t = bit(d);
                        repeated |= mask & t;
                        mask |= t;
                    }
                    let singleton = mask & !repeated;
                    orbits.push(([0, i, j, k, l], mask));
                    count[mask] += 1;
                    twice[mask] |= once[mask] & singleton;
                    once[mask] |= singleton;
                }
            }
        }
    }
    for i in 0..21 {
        for j in 0..N {
            if j >> i & 1 != 0 {
                let p = j ^ (1 << i);
                count[j] += count[p];
                twice[j] |= twice[p] | (once[j] & once[p]);
                once[j] |= once[p];
            }
        }
    }
    assert_eq!(count[ALL], 22386);
    let mut strong = vec![0usize; N];
    for x in 0..N {
        if count[x] != 0 {
            continue;
        }
        for i in 0..21 {
            let u = x | 1 << i;
            strong[x] |= twice[u] & (1 << i);
        }
    }
    (count, strong, orbits)
}
fn mul(mut f: usize, a: usize) -> usize {
    let mut v = 0;
    while f > 0 {
        v |= bit(((f.trailing_zeros() as usize + 1) * a) % 43);
        f &= f - 1;
    }
    v
}
