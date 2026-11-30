//! Verifier for branch-and-bound pebbling certificates ("bnbcert 1").
//! Claim: every r-unsolvable configuration C on the graph has |C| <= target - 1.
//! Facts used, each re-checked here in exact integer arithmetic:
//!   rows  : basic weight functions (parent map; w(r)=0; parent p of v is adjacent and p=r or w(p)>=2w(v))
//!           give  w.C <= sum(w)  for unsolvable C (Weight Function Lemma);
//!   caps  : C(v) <= cap(v) with cap(r)=0, cap(v) >= 2^d(v)-1 (a tower of 2^d reaches r);
//!   cut q : q solvable (move list replayed) => an unsolvable C is not >= q (monotonicity),
//!           so the box splits into disjoint children j: C(v_j) <= q_j-1, C(v_i) >= q_i (i<j);
//!   split : C(v) <= k  or  C(v) >= k+1;
//!   leaf  : integers Y,Z,S >= 0 with  sum_i Y_i w_i(v) + Z_v - S_v >= K  (all v)  and
//!           sum_i Y_i sum(w_i) + Z.ub - S.lb < K*target, so |C| < target on the leaf box.
use crate::graph::Graph;
use std::collections::HashMap;

pub struct Report { pub target: u64, pub leaves: usize, pub cuts: usize, pub splits: usize, pub worst_num: i128, pub k: i128 }

enum Node { Leaf(Vec<i128>, Vec<i128>, Vec<i128>), Cut(Vec<(usize, i64)>, Vec<(usize, usize)>, Vec<Option<usize>>), Split(usize, i64, usize, usize) }

fn sparse(tok: &str, len: usize) -> Result<Vec<i128>, String> {
    let mut v = vec![0i128; len];
    if tok == "-" { return Ok(v); }
    for p in tok.split_whitespace() {
        let (i, x) = p.split_once(':').ok_or("bad sparse entry")?;
        let i: usize = i.parse().map_err(|_| "bad index")?;
        let x: i128 = x.parse().map_err(|_| "bad value")?;
        if i >= len || x < 0 { return Err(format!("sparse entry out of range: {p}")); }
        v[i] = x;
    }
    Ok(v)
}

pub fn verify(text: &str) -> Result<Report, String> {
    let mut it = text.lines();
    if it.next() != Some("bnbcert 1") { return Err("header".into()); }
    let mut kv: HashMap<String, String> = HashMap::new();
    let mut rows: Vec<(Vec<i64>, Vec<i128>)> = vec![];
    let mut nodes: HashMap<usize, Node> = HashMap::new();
    for line in it {
        let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
        match key {
            "row" => {
                let (p, w) = rest.split_once(" | ").ok_or("row")?;
                rows.push((p.split_whitespace().map(|x| x.parse().unwrap()).collect(), w.split_whitespace().map(|x| x.parse().unwrap()).collect()));
            }
            "node" => {
                let (id, body) = rest.split_once(' ').ok_or("node")?;
                let id: usize = id.parse().map_err(|_| "node id")?;
                let n = if let Some(b) = body.strip_prefix("leaf Y ") {
                    let (y, b) = b.split_once(" Z ").ok_or("leaf Z")?;
                    let (z, s) = b.split_once(" S ").ok_or("leaf S")?;
                    Node::Leaf(sparse(y, rows.len())?, sparse(z, 64)?, sparse(s, 64)?)
                } else if let Some(b) = body.strip_prefix("cut ") {
                    let (q, b) = b.split_once(" moves ").ok_or("cut moves")?;
                    let (mv, kids) = b.split_once(" kids ").ok_or("cut kids")?;
                    let q = q.split(';').map(|t| { let (v, c) = t.split_once(':').unwrap(); (v.parse().unwrap(), c.parse().unwrap()) }).collect();
                    let mv = mv.split_whitespace().map(|t| { let (u, v) = t.split_once('>').unwrap(); (u.parse().unwrap(), v.parse().unwrap()) }).collect();
                    let kids = kids.split_whitespace().map(|t| if t == "-" { None } else { Some(t.parse().unwrap()) }).collect();
                    Node::Cut(q, mv, kids)
                } else if let Some(b) = body.strip_prefix("split ") {
                    let t: Vec<&str> = b.split_whitespace().collect();
                    if t.len() != 5 || t[2] != "kids" { return Err("split".into()); }
                    Node::Split(t[0].parse().unwrap(), t[1].parse().unwrap(), t[3].parse().unwrap(), t[4].parse().unwrap())
                } else { return Err(format!("node kind: {body:.20}")); };
                if nodes.insert(id, n).is_some() { return Err(format!("duplicate node {id}")); }
            }
            _ => { kv.insert(key.to_string(), rest.to_string()); }
        }
    }
    if kv.get("graph").map(|s| s.as_str()) != Some("LxL") { return Err("graph must be LxL".into()); }
    let g = Graph::lemke_square();
    let r: usize = kv["root"].parse().map_err(|_| "root")?;
    let target: u64 = kv["target"].parse().map_err(|_| "target")?;
    let k: i128 = kv["K"].parse().map_err(|_| "K")?;
    if k <= 0 { return Err("K".into()); }
    let caps: Vec<i64> = kv["caps"].split_whitespace().map(|x| x.parse().unwrap()).collect();
    let dist = g.dist_from(r);
    if caps.len() != g.n || caps[r] != 0 { return Err("caps(r) must be 0".into()); }
    for v in 0..g.n { if v != r && caps[v] < (1i64 << dist[v]) - 1 { return Err(format!("cap too small at {v}")); } }
    for (i, (p, w)) in rows.iter().enumerate() {
        if p.len() != g.n || w.len() != g.n || w[r] != 0 { return Err(format!("row {i} shape/root weight")); }
        for v in 0..g.n {
            if w[v] < 0 { return Err(format!("row {i} negative")); }
            if w[v] > 0 {
                let pv = p[v];
                if pv < 0 || !g.has_edge(v, pv as usize) { return Err(format!("row {i}: parent of {v} not adjacent")); }
                let pv = pv as usize;
                if pv != r && w[pv] < 2 * w[v] { return Err(format!("row {i}: weight at parent of {v} too small")); }
            }
        }
    }
    let rsum: Vec<i128> = rows.iter().map(|(_, w)| w.iter().sum()).collect();
    let mut rep = Report { target, leaves: 0, cuts: 0, splits: 0, worst_num: 0, k };
    let mut seen = vec![];
    let mut stack = vec![(0usize, vec![0i64; g.n], caps.clone())];
    while let Some((id, lb, ub)) = stack.pop() {
        seen.push(id);
        match nodes.get(&id).ok_or(format!("missing node {id}"))? {
            Node::Leaf(y, z, s) => {
                for v in 0..g.n {
                    let gv: i128 = rows.iter().zip(y).map(|((_, w), yi)| yi * w[v]).sum::<i128>() + z[v] - s[v];
                    if gv < k { return Err(format!("leaf {id}: coefficient at {v} below K")); }
                }
                let b: i128 = y.iter().zip(&rsum).map(|(a, b)| a * b).sum::<i128>()
                    + (0..g.n).map(|v| z[v] * ub[v] as i128 - s[v] * lb[v] as i128).sum::<i128>();
                if b >= k * target as i128 { return Err(format!("leaf {id}: bound not below target")); }
                rep.leaves += 1; rep.worst_num = rep.worst_num.max(b);
            }
            Node::Cut(q, mv, kids) => {
                let mut c = vec![0i64; g.n];
                for &(v, qv) in q { if v >= g.n || qv <= 0 { return Err("cut entry".into()); } c[v] += qv; }
                for &(u, v) in mv {
                    if !g.has_edge(u, v) || c[u] < 2 { return Err(format!("cut at node {id}: illegal move {u}>{v}")); }
                    c[u] -= 2; c[v] += 1;
                }
                if c[r] < 1 { return Err(format!("cut at node {id}: moves do not reach the root")); }
                if kids.len() != q.len() { return Err("cut kids length".into()); }
                let mut l2 = lb.clone();
                for (j, &(v, qv)) in q.iter().enumerate() {
                    let empty = l2.iter().zip(&ub).any(|(a, b)| a > b) || l2[v] > qv - 1;
                    match (kids[j], empty) {
                        (Some(ch), false) => { let mut u2 = ub.clone(); u2[v] = u2[v].min(qv - 1); stack.push((ch, l2.clone(), u2)); }
                        (None, true) => {}
                        _ => return Err(format!("cut at node {id}: child {j} presence mismatch")),
                    }
                    l2[v] = l2[v].max(qv);
                }
                rep.cuts += 1;
            }
            Node::Split(v, kk, a, b) => {
                let mut u2 = ub.clone(); u2[*v] = u2[*v].min(*kk); stack.push((*a, lb.clone(), u2));
                let mut l2 = lb.clone(); l2[*v] = l2[*v].max(kk + 1); stack.push((*b, l2, ub.clone()));
                rep.splits += 1;
            }
        }
    }
    seen.sort(); let nseen = seen.len(); seen.dedup();
    if seen.len() != nseen { return Err("node reached twice".into()); }
    Ok(rep)
}
