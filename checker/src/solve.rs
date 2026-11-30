//! Exact r-solvability of a pebbling configuration.
//!
//! Search: depth-first over pebbling moves with a transposition table of configurations proven
//! unsolvable. Soundness rests on three facts:
//! * the move graph is acyclic (every move removes one pebble), so a configuration whose
//!   subtree was fully explored without success is unsolvable from any path;
//! * the distance potential W(C) = sum_v C(v) 2^(e - d(v,r)) (e = ecc(r)) never increases
//!   under a move, and any configuration with a pebble on r has W >= 2^e, so W < 2^e prunes;
//! * if a neighbour of r holds 2 pebbles the configuration is solvable in one move.
//! A `Solvable` answer carries the move list; `replay` re-checks it independently.
use crate::graph::Graph;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub struct FxHasher {
    h: u64,
}
impl FxHasher {
    #[inline]
    fn add(&mut self, w: u64) {
        self.h = (self.h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}
impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(b));
        }
    }
    fn finish(&self) -> u64 {
        self.h
    }
}
pub type FxSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

/// Pebble counts, indexed by vertex. Graphs have at most 64 vertices; total pebbles <= 255.
pub type Config = [u8; 64];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Solvable(Vec<(usize, usize)>),
    Unsolvable,
    Unknown,
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_nodes: u64,
    pub max_memo: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Limits { max_nodes: 20_000_000, max_memo: 6_000_000 }
    }
}

pub struct Solver<'g> {
    pub g: &'g Graph,
    pub r: usize,
    pub ecc: u32,
    pw: Vec<u128>,
    target_w: u128,
    arcs: Vec<(usize, usize)>,
    memo: FxSet<Config>,
    pub nodes: u64,
    pub total_nodes: u64,
    lim: Limits,
    aborted: bool,
    path: Vec<(usize, usize)>,
    /// One BFS tree of G - r per neighbour c of r: (order by depth, parent candidates, depth).
    branches: Vec<Branch>,
    pub wfl_accepts: u64,
}

/// A breadth-first tree of G - r hanging from a neighbour of r, for the WFL quick-accept.
struct Branch {
    order: Vec<usize>,
    cand: Vec<Vec<usize>>,
    depth: Vec<u32>,
    maxd: u32,
}

pub fn total(c: &Config) -> u32 {
    c.iter().map(|&x| x as u32).sum()
}

impl<'g> Solver<'g> {
    pub fn new(g: &'g Graph, r: usize, lim: Limits) -> Solver<'g> {
        assert!(g.n <= 64 && r < g.n && g.is_connected());
        let d = g.dist_from(r);
        let ecc = *d.iter().max().unwrap();
        assert!(ecc < 120);
        let pw: Vec<u128> = d.iter().map(|&x| 1u128 << (ecc - x)).collect();
        // Arcs v->u, never out of r and never into r (entering r is the one-move win check).
        let mut toward = Vec::new();
        let mut side = Vec::new();
        let mut away = Vec::new();
        for v in 0..g.n {
            if v == r {
                continue;
            }
            for &u in &g.adj[v] {
                if u == r {
                    continue;
                }
                if d[u] < d[v] {
                    toward.push((v, u));
                } else if d[u] == d[v] {
                    side.push((v, u));
                } else {
                    away.push((v, u));
                }
            }
        }
        toward.sort_by_key(|&(v, _)| d[v]);
        let mut branches = Vec::new();
        for &c0 in &g.adj[r] {
            let mut depth = vec![u32::MAX; g.n];
            let mut order = vec![c0];
            depth[c0] = 0;
            let mut i = 0;
            while i < order.len() {
                let x = order[i];
                i += 1;
                for &y in &g.adj[x] {
                    if y != r && depth[y] == u32::MAX {
                        depth[y] = depth[x] + 1;
                        order.push(y);
                    }
                }
            }
            let cand = (0..g.n)
                .map(|v| if v == r || v == c0 || depth[v] == u32::MAX { vec![] } else {
                    g.adj[v].iter().copied().filter(|&u| u != r && depth[u] != u32::MAX && depth[u] + 1 == depth[v]).collect()
                })
                .collect();
            let maxd = *order.iter().map(|v| &depth[*v]).max().unwrap();
            assert!(maxd < 100);
            branches.push(Branch { order, cand, depth, maxd });
        }
        let mut arcs = toward;
        arcs.extend(side);
        arcs.extend(away);
        Solver {
            g,
            r,
            ecc,
            pw,
            target_w: 1u128 << ecc,
            arcs,
            memo: FxSet::default(),
            nodes: 0,
            total_nodes: 0,
            lim,
            aborted: false,
            path: Vec::new(),
            branches,
            wfl_accepts: 0,
        }
    }
    /// Weight Function Lemma quick accept. For each neighbour c of r, build a tree of G - r by
    /// letting every vertex pick, among its BFS parents, the one holding the most pebbles; then
    /// choose the best root-closed subtree S by exact integer DP of
    /// sum_{v in S} (C(v) - 1) 2^(maxd - depth v). A positive value means w.C > w.1 for a valid
    /// tree strategy, so C is solvable; the lemma's proof is constructive and the moves are
    /// returned (push any vertex of S holding 2 pebbles to its parent).
    pub fn wfl_accept(&self, c: &Config) -> Option<Vec<(usize, usize)>> {
        let n = self.g.n;
        let mut h = [0i128; 64];
        let mut par = [usize::MAX; 64];
        for b in &self.branches {
            for &v in b.order.iter().rev() {
                let mut val = (c[v] as i128 - 1) << (b.maxd - b.depth[v]);
                // children already folded into h[v] (initialised below)
                val += h[v];
                h[v] = val;
                if b.depth[v] > 0 {
                    let p = *b.cand[v].iter().max_by_key(|&&u| c[u]).unwrap();
                    par[v] = p;
                    if val > 0 {
                        h[p] += val;
                    }
                }
            }
            let c0 = b.order[0];
            let ok = h[c0] > 0;
            if ok {
                // S = vertices with h > 0 whose whole parent chain has h > 0.
                let mut ins = [false; 64];
                ins[c0] = true;
                for &v in &b.order[1..] {
                    ins[v] = h[v] > 0 && ins[par[v]];
                }
                let mut cc = *c;
                let mut moves = Vec::new();
                loop {
                    if cc[self.r] >= 1 {
                        return Some(moves);
                    }
                    let v = match b.order.iter().rev().copied().find(|&v| ins[v] && cc[v] >= 2) {
                        Some(v) => v,
                        None => panic!("WFL realisation stalled: invariant broken"),
                    };
                    let p = if v == c0 { self.r } else { par[v] };
                    cc[v] -= 2;
                    cc[p] += 1;
                    moves.push((v, p));
                }
            }
            for &v in &b.order {
                h[v] = 0;
            }
            let _ = n;
        }
        None
    }
    pub fn memo_len(&self) -> usize {
        self.memo.len()
    }
    pub fn clear_memo(&mut self) {
        self.memo.clear();
        self.memo.shrink_to_fit();
    }
    pub fn potential(&self, c: &Config) -> u128 {
        (0..self.g.n).map(|v| c[v] as u128 * self.pw[v]).sum()
    }
    /// True when W(C) < 2^ecc, which already proves C unsolvable.
    pub fn trivially_unsolvable(&self, c: &Config) -> bool {
        c[self.r] == 0 && self.potential(c) < self.target_w
    }
    pub fn solve(&mut self, c: &Config) -> Outcome {
        assert!(total(c) <= 255);
        if c[self.r] >= 1 {
            return Outcome::Solvable(vec![]);
        }
        self.nodes = 0;
        self.aborted = false;
        self.path.clear();
        let mut cc = *c;
        let w = self.potential(&cc);
        let ok = self.dfs(&mut cc, w);
        self.total_nodes += self.nodes;
        if ok {
            Outcome::Solvable(std::mem::take(&mut self.path))
        } else if self.aborted {
            Outcome::Unknown
        } else {
            Outcome::Unsolvable
        }
    }
    fn dfs(&mut self, c: &mut Config, w: u128) -> bool {
        self.nodes += 1;
        if self.nodes > self.lim.max_nodes {
            self.aborted = true;
            return false;
        }
        for &u in &self.g.adj[self.r] {
            if c[u] >= 2 {
                self.path.push((u, self.r));
                return true;
            }
        }
        if w < self.target_w || self.memo.contains(c) {
            return false;
        }
        if let Some(m) = self.wfl_accept(c) {
            self.wfl_accepts += 1;
            self.path.extend(m);
            return true;
        }
        for i in 0..self.arcs.len() {
            let (v, u) = self.arcs[i];
            if c[v] < 2 {
                continue;
            }
            let nw = w + self.pw[u] - 2 * self.pw[v];
            if nw < self.target_w {
                continue;
            }
            c[v] -= 2;
            c[u] += 1;
            self.path.push((v, u));
            let ok = self.dfs(c, nw);
            c[v] += 2;
            c[u] -= 1;
            if ok {
                return true;
            }
            self.path.pop();
            if self.aborted {
                return false;
            }
        }
        if self.memo.len() < self.lim.max_memo {
            self.memo.insert(*c);
        }
        false
    }
}

/// Independent check that a move list is legal and puts a pebble on r.
pub fn replay(g: &Graph, r: usize, c: &Config, moves: &[(usize, usize)]) -> bool {
    let mut c = *c;
    for &(v, u) in moves {
        if !g.has_edge(v, u) || c[v] < 2 {
            return false;
        }
        c[v] -= 2;
        c[u] += 1;
    }
    c[r] >= 1
}

/// Reference solver for tests: exhaustive search over every reachable configuration,
/// no potential pruning, every arc allowed. Only for small graphs.
pub fn brute_solvable(g: &Graph, r: usize, c: &Config) -> bool {
    let mut seen: FxSet<Config> = FxSet::default();
    let mut stack = vec![*c];
    while let Some(x) = stack.pop() {
        if x[r] >= 1 {
            return true;
        }
        if !seen.insert(x) {
            continue;
        }
        for v in 0..g.n {
            if x[v] >= 2 {
                for &u in &g.adj[v] {
                    let mut y = x;
                    y[v] -= 2;
                    y[u] += 1;
                    stack.push(y);
                }
            }
        }
    }
    false
}

/// Calls `f` on every configuration of exactly `m` pebbles on V \ {r}.
pub fn for_each_config(n: usize, r: usize, m: u32, f: &mut dyn FnMut(&Config) -> bool) -> bool {
    let verts: Vec<usize> = (0..n).filter(|&v| v != r).collect();
    let mut c = [0u8; 64];
    fn rec(i: usize, left: u32, verts: &[usize], c: &mut Config, f: &mut dyn FnMut(&Config) -> bool) -> bool {
        if i + 1 == verts.len() {
            c[verts[i]] = left as u8;
            let go = f(c);
            c[verts[i]] = 0;
            return go;
        }
        for k in (0..=left).rev() {
            c[verts[i]] = k as u8;
            if !rec(i + 1, left - k, verts, c, f) {
                c[verts[i]] = 0;
                return false;
            }
        }
        c[verts[i]] = 0;
        true
    }
    if verts.is_empty() {
        return true;
    }
    rec(0, m, &verts, &mut c, f)
}

pub struct RootPi {
    pub pi: u32,
    pub witness: Config,
    pub checked: u64,
    pub unknown: u64,
}

/// Exact rooted pebbling number pi(G, r) by exhaustion, starting from the classical lower
/// bound max(2^ecc, n) (both with explicit unsolvable witnesses of size bound-1).
pub fn rooted_pebbling_number(g: &Graph, r: usize, lim: Limits) -> Result<RootPi, String> {
    let mut s = Solver::new(g, r, lim);
    let d = g.dist_from(r);
    let far = (0..g.n).max_by_key(|&v| d[v]).unwrap();
    let mut witness = [0u8; 64];
    if (1u32 << s.ecc) >= g.n as u32 {
        witness[far] = ((1u32 << s.ecc) - 1) as u8;
    } else {
        for v in 0..g.n {
            if v != r {
                witness[v] = 1;
            }
        }
    }
    if s.solve(&witness) != Outcome::Unsolvable {
        return Err("lower-bound witness not unsolvable".into());
    }
    let mut m = total(&witness) + 1;
    let mut checked = 0u64;
    let mut unknown = 0u64;
    loop {
        let mut found: Option<Config> = None;
        for_each_config(g.n, r, m, &mut |c| {
            checked += 1;
            match s.solve(c) {
                Outcome::Solvable(p) => {
                    assert!(replay(g, r, c, &p), "solver returned an illegal move list");
                    true
                }
                Outcome::Unsolvable => {
                    found = Some(*c);
                    false
                }
                Outcome::Unknown => {
                    unknown += 1;
                    true
                }
            }
        });
        if unknown > 0 {
            return Err(format!("{unknown} configurations hit the node budget at m={m}"));
        }
        match found {
            Some(c) => {
                witness = c;
                m += 1;
            }
            None => return Ok(RootPi { pi: m, witness, checked, unknown }),
        }
    }
}
