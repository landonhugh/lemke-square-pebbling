//! Exact checker for weight-function-lemma (WFL) certificates (Hurlbert's LP technique).
//!
//! WFL: let T be a tree containing root r, w >= 0 with w(r) = 0, w = 0 off T, and
//! w(p(v)) >= 2 w(v) whenever the tree parent p(v) is not r. If C is r-unsolvable then
//! w.C <= w.1. (Proof: if w.C > w.1, some v with w(v) > 0 has C(v) >= 2; move toward p(v);
//! the weight does not drop; induct on |C|. No geodesic assumption is needed.)
//!
//! Certificate: strategies (T_t, w_t) with integer weights and integer multipliers a_t >= 0,
//! and an integer D > 0 with sum_t a_t w_t(v) >= D for every v != r. Then every r-unsolvable C
//! has D |C| <= sum_t a_t (w_t . 1) =: B, so pi(G, r) <= floor(B / D) + 1.
//!
//! Text format (whitespace separated, '#' starts a comment):
//!   graph <name> | graph edges <n> <m> u1 v1 ... um vm
//!   root <r>
//!   den <D>
//!   strategy <a_t>
//!   parent <p_0> ... <p_{n-1}>     (-1 = not in tree; the root's own entry is ignored)
//!   weight <w_0> ... <w_{n-1}>
//!   (repeat strategy blocks)
use crate::graph::Graph;

pub struct Strategy {
    pub alpha: u128,
    pub parent: Vec<i64>,
    pub weight: Vec<u128>,
}
pub struct Certificate {
    pub g: Graph,
    pub root: usize,
    pub den: u128,
    pub strategies: Vec<Strategy>,
}
#[derive(Debug)]
pub struct Verdict {
    pub numerator: u128,
    pub den: u128,
    pub max_unsolvable: u128,
    pub pi_upper: u128,
    pub strategies: usize,
}

pub fn parse(text: &str) -> Result<Certificate, String> {
    let toks: Vec<&str> = text
        .lines()
        .map(|l| l.split('#').next().unwrap())
        .flat_map(|l| l.split_whitespace())
        .collect();
    let mut i = 0;
    let mut next = || -> Result<&str, String> {
        let t = toks.get(i).copied().ok_or("unexpected end of certificate")?;
        i += 1;
        Ok(t)
    };
    let num = |t: &str| t.parse::<i128>().map_err(|e| format!("bad number {t}: {e}"));
    let mut g: Option<Graph> = None;
    let (mut root, mut den) = (None, None);
    let mut strategies = Vec::new();
    loop {
        let kw = match next() {
            Ok(k) => k,
            Err(_) => break,
        };
        match kw {
            "graph" => {
                let name = next()?;
                if name == "edges" {
                    let n = num(next()?)? as usize;
                    let m = num(next()?)? as usize;
                    let mut e = Vec::with_capacity(m);
                    for _ in 0..m {
                        e.push((num(next()?)? as usize, num(next()?)? as usize));
                    }
                    g = Some(Graph::from_edges(n, &e, "edges"));
                } else {
                    g = Some(Graph::by_name(name).ok_or(format!("unknown graph {name}"))?);
                }
            }
            "root" => root = Some(num(next()?)? as usize),
            "den" => den = Some(num(next()?)? as u128),
            "strategy" => {
                let n = g.as_ref().ok_or("graph must come first")?.n;
                let alpha = num(next()?)?;
                if alpha < 0 {
                    return Err("negative multiplier".into());
                }
                if next()? != "parent" {
                    return Err("expected parent".into());
                }
                let mut parent = Vec::with_capacity(n);
                for _ in 0..n {
                    parent.push(num(next()?)? as i64);
                }
                if next()? != "weight" {
                    return Err("expected weight".into());
                }
                let mut weight = Vec::with_capacity(n);
                for _ in 0..n {
                    let w = num(next()?)?;
                    if w < 0 {
                        return Err("negative weight".into());
                    }
                    weight.push(w as u128);
                }
                strategies.push(Strategy { alpha: alpha as u128, parent, weight });
            }
            other => return Err(format!("unknown keyword {other}")),
        }
    }
    Ok(Certificate {
        g: g.ok_or("missing graph")?,
        root: root.ok_or("missing root")?,
        den: den.ok_or("missing den")?,
        strategies,
    })
}

pub fn verify(c: &Certificate) -> Result<Verdict, String> {
    let (g, r, n) = (&c.g, c.root, c.g.n);
    if r >= n || c.den == 0 {
        return Err("bad root or den".into());
    }
    let mut cover = vec![0u128; n];
    let mut num: u128 = 0;
    for (t, s) in c.strategies.iter().enumerate() {
        let in_tree = |v: usize| v == r || s.parent[v] >= 0;
        if s.weight[r] != 0 {
            return Err(format!("strategy {t}: w(root) != 0"));
        }
        for v in 0..n {
            if v == r {
                continue;
            }
            if s.parent[v] >= 0 {
                let p = s.parent[v] as usize;
                if p >= n || !g.has_edge(v, p) {
                    return Err(format!("strategy {t}: parent of {v} is not a neighbour"));
                }
                // walk to the root: must arrive within n steps through tree vertices
                let (mut x, mut steps) = (v, 0);
                while x != r {
                    if s.parent[x] < 0 || steps > n {
                        return Err(format!("strategy {t}: vertex {v} does not reach the root"));
                    }
                    x = s.parent[x] as usize;
                    steps += 1;
                }
                if p != r && s.weight[p] < 2 * s.weight[v] {
                    return Err(format!("strategy {t}: halving fails at {v} (parent {p})"));
                }
            } else if s.weight[v] != 0 {
                return Err(format!("strategy {t}: weight on {v} outside the tree"));
            }
            let _ = in_tree;
        }
        let wsum: u128 = s.weight.iter().sum();
        num = num.checked_add(s.alpha.checked_mul(wsum).ok_or("overflow")?).ok_or("overflow")?;
        for v in 0..n {
            cover[v] = cover[v].checked_add(s.alpha.checked_mul(s.weight[v]).ok_or("overflow")?).ok_or("overflow")?;
        }
    }
    for v in 0..n {
        if v != r && cover[v] < c.den {
            return Err(format!("cover fails at vertex {v}: {} < {}", cover[v], c.den));
        }
    }
    let max_unsolvable = num / c.den;
    Ok(Verdict { numerator: num, den: c.den, max_unsolvable, pi_upper: max_unsolvable + 1, strategies: c.strategies.len() })
}
