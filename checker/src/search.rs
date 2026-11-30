//! Randomised local search for large r-unsolvable configurations.
//! Every accepted configuration is proven unsolvable by the exact solver (or by the potential
//! test W < 2^ecc); `Unknown` (node budget hit) is never accepted.
use crate::graph::Graph;
use crate::solve::{total, Config, Limits, Outcome, Solver};

pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

#[derive(Default, Debug)]
pub struct Report {
    pub best_size: u32,
    pub best: Vec<(usize, u8)>,
    pub best_nontrivial_size: u32,
    pub best_nontrivial: Vec<(usize, u8)>,
    pub evaluated: u64,
    pub exact_unsolvable: u64,
    pub trivial_unsolvable: u64,
    pub solvable: u64,
    pub unknown: u64,
    pub nodes: u64,
    pub memo: usize,
}

pub fn sparse(c: &Config, n: usize) -> Vec<(usize, u8)> {
    (0..n).filter(|&v| c[v] > 0).map(|v| (v, c[v])).collect()
}

/// Local search at root r. Moves: add one pebble, or shift k pebbles between vertices,
/// vertex choice biased toward vertices far from r. Restarts from seeds every `restart` steps.
pub fn local_search(g: &Graph, r: usize, iters: u64, seed: u64, lim: Limits, restart: u64) -> Report {
    let mut s = Solver::new(g, r, lim);
    let d = g.dist_from(r);
    let ecc = s.ecc;
    let mut rng = Rng::new(seed);
    // vertex sampling table, weight 4^d
    let mut table = Vec::new();
    for v in 0..g.n {
        if v != r {
            for _ in 0..(1usize << (2 * d[v] as usize)).min(4096) {
                table.push(v);
            }
        }
    }
    let far: Vec<usize> = (0..g.n).filter(|&v| d[v] == ecc).collect();
    let mut rep = Report::default();
    // Seeds: 0 = tower of 2^e - 1 on a far vertex, partly scattered; 1 = one pebble on every
    // non-root vertex (n - 1, unsolvable, nontrivial); 2 = ones on a random vertex subset plus a
    // far tower, shrunk until the exact solver proves it unsolvable.
    let n = g.n;
    let seed_cfg = |rng: &mut Rng, s: &mut Solver| -> Config {
        let kind = rng.below(3);
        let mut c = [0u8; 64];
        if kind == 1 {
            for v in 0..n { if v != r { c[v] = 1; } }
            return c;
        }
        let v = far[rng.below(far.len())];
        if kind == 0 {
            c[v] = ((1u32 << ecc) - 1) as u8;
            let k = rng.below(((1usize << ecc) / 2).max(1));
            for _ in 0..k {
                if c[v] == 0 { break; }
                c[v] -= 1;
                let u = table[rng.below(table.len())];
                c[u] += 1;
            }
            return c;
        }
        let p = 20 + rng.below(70);
        for u in 0..n { if u != r && rng.below(100) < p { c[u] = 1; } }
        c[v] = (1 + rng.below((1usize << ecc) - 1)) as u8;
        for _ in 0..64 {
            if s.trivially_unsolvable(&c) || s.solve(&c) == Outcome::Unsolvable { return c; }
            if c[v] > 1 { c[v] /= 2; } else { break; }
        }
        let mut t = [0u8; 64];
        t[v] = ((1u32 << ecc) - 1) as u8;
        t
    };
    let mut cur = seed_cfg(&mut rng, &mut s);
    // make sure the start is unsolvable; fall back to the pure tower
    if s.solve(&cur) != Outcome::Unsolvable {
        cur = [0u8; 64];
        cur[far[0]] = ((1u32 << ecc) - 1) as u8;
    }
    let record = |c: &Config, rep: &mut Report, s: &Solver| {
        let t = total(c);
        if t > rep.best_size {
            rep.best_size = t;
            rep.best = sparse(c, g.n);
        }
        if !s.trivially_unsolvable(c) && t > rep.best_nontrivial_size {
            rep.best_nontrivial_size = t;
            rep.best_nontrivial = sparse(c, g.n);
        }
    };
    record(&cur, &mut rep, &s);
    for it in 0..iters {
        if restart > 0 && it % restart == restart - 1 {
            let c = seed_cfg(&mut rng, &mut s);
            if s.solve(&c) == Outcome::Unsolvable {
                cur = c;
            }
        }
        let mut cand = cur;
        let roll = rng.below(10);
        if roll < 4 {
            let v = table[rng.below(table.len())];
            cand[v] += 1;
        } else {
            let k = 1 + rng.below(if roll < 8 { 1 } else { 4 });
            for _ in 0..k {
                let occ: Vec<usize> = (0..g.n).filter(|&v| cand[v] > 0).collect();
                let u = occ[rng.below(occ.len())];
                let v = if rng.below(2) == 0 { table[rng.below(table.len())] } else { g.adj[u][rng.below(g.adj[u].len())] };
                if v == r {
                    continue;
                }
                cand[u] -= 1;
                cand[v] += 1;
            }
        }
        if total(&cand) > 250 {
            continue;
        }
        rep.evaluated += 1;
        if s.trivially_unsolvable(&cand) {
            rep.trivial_unsolvable += 1;
            cur = cand;
            record(&cur, &mut rep, &s);
            continue;
        }
        match s.solve(&cand) {
            Outcome::Unsolvable => {
                rep.exact_unsolvable += 1;
                cur = cand;
                record(&cur, &mut rep, &s);
            }
            Outcome::Solvable(_) => rep.solvable += 1,
            Outcome::Unknown => rep.unknown += 1,
        }
    }
    rep.nodes = s.total_nodes;
    rep.memo = s.memo_len();
    rep
}
