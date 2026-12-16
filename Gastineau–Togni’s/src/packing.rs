// Exact finite-domain search. A special edge occupies the union of the closed
// neighborhoods of its ends. Ordinary colors use incidence masks at vertices.
#![allow(dead_code)]
use crate::graph::*;
pub const CAP: usize = MAX * 3 / 2;
#[derive(Clone)]
pub struct Instance {
    pub m: usize,
    pub edges: [Edge; CAP],
    pub ball: [Mask; CAP],
    occupied_by: [Mask; CAP],
    pub allow: [u8; CAP],
}
impl Instance {
    pub fn new(g: &Graph) -> Self {
        Self::radius(g, 3)
    }
    // A special edge forbids vertex distances <= radius - 1.
    // Compare a radius-one neighborhood with a radius-(radius-2)
    // neighborhood of each special edge already selected.
    pub fn radius(g: &Graph, radius: usize) -> Self {
        assert!(radius >= 2);
        let mut p = Self {
            m: 0,
            edges: [(0, 0); CAP],
            ball: [0; CAP],
            occupied_by: [0; CAP],
            allow: [15; CAP],
        };
        for e in g.edges() {
            p.edges[p.m] = e;
            p.ball[p.m] = g.grow((1 << e.0) | (1 << e.1));
            let mut mask = (1 << e.0) | (1 << e.1);
            for _ in 2..radius {
                mask = g.grow(mask);
            }
            p.occupied_by[p.m] = mask;
            p.m += 1
        }
        p
    }
    pub fn forbid(&mut self, vertices: Mask) {
        for i in 0..self.m {
            let (a, b) = self.edges[i];
            if vertices & ((1 << a) | (1 << b)) != 0 {
                self.allow[i] &= 7
            }
        }
    }
    pub fn solve(&self) -> Option<[u8; CAP]> {
        self.at_most(self.m)
    }
    pub fn at_most(&self, budget: usize) -> Option<[u8; CAP]> {
        let mut out = [255; CAP];
        // Ordinary colors may only be permuted when domains are symmetric.
        let sym = self.allow[..self.m].iter().all(|x| (x & 7) == 7);
        if self.visit(
            (1 << self.m) - 1,
            0,
            &mut [0; MAX],
            if sym { 0 } else { 7 },
            budget,
            &mut out,
        ) {
            Some(out)
        } else {
            None
        }
    }
    fn visit(
        &self,
        open: u64,
        occupied: Mask,
        at: &mut [u8; MAX],
        seen: u8,
        budget: usize,
        sol: &mut [u8; CAP],
    ) -> bool {
        if open == 0 {
            return true;
        }
        let mut best = 5;
        let mut which = 0;
        let mut options = 0;
        let mut iter = open;
        while iter != 0 {
            let j = iter.trailing_zeros() as usize;
            iter &= iter - 1;
            let (a, b) = self.edges[j];
            let mut choices = self.allow[j] & !(at[a] | at[b]);
            if budget == 0 || occupied & self.ball[j] != 0 {
                choices &= 7
            }
            let sz = choices.count_ones();
            if sz == 0 {
                return false;
            }
            if sz < best {
                which = j;
                best = sz;
                options = choices;
                if sz == 1 {
                    break;
                }
            }
        }
        let (a, b) = self.edges[which];
        let rest = open ^ (1 << which);
        options &= (seen | (seen + 1) | 8) & 15;
        while options != 0 {
            let color = options.trailing_zeros() as u8;
            let bit = 1 << color;
            options &= options - 1;
            at[a] |= bit;
            at[b] |= bit;
            sol[which] = color;
            let next = if color == 3 {
                occupied | self.occupied_by[which]
            } else {
                occupied
            };
            let left = budget - usize::from(color == 3);
            if self.visit(rest, next, at, seen | (bit & 7), left, sol) {
                return true;
            }
            at[a] ^= bit;
            at[b] ^= bit;
        }
        false
    }
    pub fn packed(&self, sol: &[u8; CAP]) -> Vec<u8> {
        let mut bytes = vec![0; self.m.div_ceil(4)];
        for i in 0..self.m {
            assert!(sol[i] < 4);
            bytes[i / 4] |= sol[i] << (2 * (i % 4))
        }
        bytes
    }
    pub fn colors(&self, sol: &[u8; CAP]) -> String {
        sol[..self.m].iter().map(|&c| (b'0' + c) as char).collect()
    }
}
