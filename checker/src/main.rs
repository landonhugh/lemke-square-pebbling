use pebbling_rs::graph::Graph;
use pebbling_rs::search::local_search;
use pebbling_rs::solve::{brute_solvable, for_each_config, replay, rooted_pebbling_number, Config, Limits, Outcome, Solver};
use pebbling_rs::{bnb, wfl, VERSION};
use std::time::Instant;

fn usage() -> ! {
    eprintln!(
        "{VERSION}
usage:
  pebbling sanity                      known pebbling numbers + solver vs brute force
  pebbling pi <graph> [root]           exact pi(G,r) (all roots if omitted)
  pebbling check <graph> <root> <v:c,v:c,...>   decide one configuration
  pebbling search <graph> <root> <iters> <seed> [node_budget] [restart]
  pebbling wfl-verify <cert.txt>       exact weight-function certificate check
graphs: L, LxL, LxK2, P3xP3, Pn, Cn, Kn, Qn, petersen.  LxL vertex (a,b) = 8a+b; root may be a,b"
    );
    std::process::exit(2)
}
fn arg(a: &[String], i: usize) -> &str {
    a.get(i).map(|s| s.as_str()).unwrap_or_else(|| usage())
}
fn graph(name: &str) -> Graph {
    Graph::by_name(name).unwrap_or_else(|| usage())
}
fn vertex(s: &str) -> usize {
    if let Some((a, b)) = s.split_once(',') {
        a.parse::<usize>().unwrap() * 8 + b.parse::<usize>().unwrap()
    } else {
        s.parse().unwrap()
    }
}
fn log(msg: &str) {
    println!("[{VERSION}] {msg}");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match arg(&a, 1) {
        "sanity" => sanity(),
        "pi" => {
            let g = graph(arg(&a, 2));
            let roots: Vec<usize> = match a.get(3) { Some(s) => vec![vertex(s)], None => (0..g.n).collect() };
            let mut best = 0;
            for r in roots {
                let t = Instant::now();
                match rooted_pebbling_number(&g, r, Limits::default()) {
                    Ok(p) => {
                        best = best.max(p.pi);
                        log(&format!("{} root {r}: pi={} configs={} witness={:?} ({:.2}s)", g.name, p.pi, p.checked,
                            pebbling_rs::search::sparse(&p.witness, g.n), t.elapsed().as_secs_f64()));
                    }
                    Err(e) => log(&format!("{} root {r}: ERROR {e}", g.name)),
                }
            }
            log(&format!("{}: max over requested roots = {best}", g.name));
        }
        "check" => {
            let g = graph(arg(&a, 2));
            let r = vertex(arg(&a, 3));
            let mut c: Config = [0; 64];
            for part in arg(&a, 4).split(';') {
                let (v, k) = part.rsplit_once(':').unwrap_or_else(|| usage());
                c[vertex(v)] += k.parse::<u8>().unwrap();
            }
            let mut s = Solver::new(&g, r, Limits { max_nodes: 2_000_000_000, max_memo: 20_000_000 });
            let t = Instant::now();
            let out = s.solve(&c);
            let verdict = match &out {
                Outcome::Solvable(m) => format!("SOLVABLE in {} moves (replay ok={})", m.len(), replay(&g, r, &c, m)),
                Outcome::Unsolvable => "UNSOLVABLE".into(),
                Outcome::Unknown => "UNKNOWN (budget)".into(),
            };
            if let Outcome::Solvable(m) = &out {
                if std::env::var("PEBBLING_MOVES").is_ok() {
                    println!("MOVES {}", m.iter().map(|(u, v)| format!("{u}>{v}")).collect::<Vec<_>>().join(" "));
                }
            }
            log(&format!("{} root {r} size {} W={} : {verdict} nodes={} memo={} {:.2}s",
                g.name, pebbling_rs::solve::total(&c), s.potential(&c), s.nodes, s.memo_len(), t.elapsed().as_secs_f64()));
        }
        "minimize" => {
            // Greedy minimal solvable sub-configuration q <= C (each removal re-checked exactly),
            // printed with a move witness. Reads one configuration per stdin line when arg 4 is "-".
            let g = graph(arg(&a, 2));
            let r = vertex(arg(&a, 3));
            let budget: u64 = a.get(5).and_then(|x| x.parse().ok()).unwrap_or(2_000_000);
            let mut s = Solver::new(&g, r, Limits { max_nodes: budget, max_memo: 2_000_000 });
            let d = g.dist_from(r);
            let parse = |spec: &str| -> Config {
                let mut c: Config = [0; 64];
                for part in spec.trim().split(';').filter(|p| !p.is_empty()) {
                    let (v, k) = part.rsplit_once(':').unwrap();
                    c[v.parse::<usize>().unwrap()] += k.parse::<u8>().unwrap();
                }
                c
            };
            let lines: Box<dyn Iterator<Item = String>> = if arg(&a, 4) == "-" {
                Box::new(std::io::stdin().lines().map(|l| l.unwrap()))
            } else { Box::new(std::iter::once(arg(&a, 4).to_string())) };
            for line in lines {
                let mut c = parse(&line);
                match s.solve(&c) {
                    Outcome::Solvable(_) => {}
                    Outcome::Unsolvable => { println!("UNSOLVABLE"); continue; }
                    Outcome::Unknown => { println!("UNKNOWN"); continue; }
                }
                // remove pebbles, nearest-to-root vertices first, while still solvable
                let mut order: Vec<usize> = (0..g.n).filter(|&v| c[v] > 0).collect();
                order.sort_by_key(|&v| (d[v], c[v]));
                // per vertex, binary search the largest removable amount (solvability is monotone)
                for &v in &order {
                    let (mut lo, mut hi) = (0u8, c[v]);
                    let orig = c[v];
                    while lo < hi {
                        let mid = hi - (hi - lo) / 2;
                        c[v] = orig - mid;
                        if matches!(s.solve(&c), Outcome::Solvable(_)) { lo = mid } else { hi = mid - 1 }
                    }
                    c[v] = orig - lo;
                }
                let mv = match s.solve(&c) { Outcome::Solvable(m) => m, _ => unreachable!() };
                assert!(replay(&g, r, &c, &mv));
                let q: Vec<String> = (0..g.n).filter(|&v| c[v] > 0).map(|v| format!("{v}:{}", c[v])).collect();
                println!("Q {} MOVES {}", q.join(";"), mv.iter().map(|(u, v)| format!("{u}>{v}")).collect::<Vec<_>>().join(" "));
            }
        }
        "search" => {
            let g = graph(arg(&a, 2));
            let r = vertex(arg(&a, 3));
            let iters: u64 = arg(&a, 4).parse().unwrap();
            let seed: u64 = arg(&a, 5).parse().unwrap();
            let budget: u64 = a.get(6).map(|s| s.parse().unwrap()).unwrap_or(2_000_000);
            let restart: u64 = a.get(7).map(|s| s.parse().unwrap()).unwrap_or(0);
            let t = Instant::now();
            let rep = local_search(&g, r, iters, seed, Limits { max_nodes: budget, max_memo: 6_000_000 }, restart);
            log(&format!("{} root {r} seed {seed}: largest unsolvable={} {:?}", g.name, rep.best_size, rep.best));
            log(&format!("  largest NONTRIVIAL (W>=2^ecc) unsolvable={} {:?}", rep.best_nontrivial_size, rep.best_nontrivial));
            log(&format!("  evaluated={} exact_unsolvable={} trivial={} solvable={} unknown={} nodes={} memo={} {:.1}s",
                rep.evaluated, rep.exact_unsolvable, rep.trivial_unsolvable, rep.solvable, rep.unknown, rep.nodes, rep.memo, t.elapsed().as_secs_f64()));
        }
        "bnb-verify" => {
            let text = std::fs::read_to_string(arg(&a, 2)).expect("read cert");
            match bnb::verify(&text) {
                Ok(v) => log(&format!("VALID bnb certificate: {} leaves, {} cuts, {} splits; worst leaf bound {:.6} < {} => every unsolvable C has |C| <= {} ; pi(G,r) <= {}",
                    v.leaves, v.cuts, v.splits, v.worst_num as f64 / v.k as f64, v.target, v.target - 1, v.target)),
                Err(e) => { log(&format!("INVALID: {e}")); std::process::exit(1) }
            }
        }
        "wfl-verify" => {
            let text = std::fs::read_to_string(arg(&a, 2)).expect("read cert");
            match wfl::parse(&text).and_then(|c| wfl::verify(&c).map(|v| (c.root, c.g.name.clone(), v))) {
                Ok((r, name, v)) => log(&format!("VALID {name} root {r}: {} strategies, max unsolvable <= {}/{} => {} ; pi(G,r) <= {}",
                    v.strategies, v.numerator, v.den, v.max_unsolvable, v.pi_upper)),
                Err(e) => { log(&format!("INVALID: {e}")); std::process::exit(1) }
            }
        }
        _ => usage(),
    }
}

/// Known values: pi(P_n)=2^(n-1), pi(C5)=5, pi(C6)=8, pi(C7)=11, pi(K_n)=n, pi(Q3)=8,
/// pi(Petersen)=10, pi(L)=8, pi(P3xP3)=16 (Chung: products of paths).
fn sanity() {
    let cases: Vec<(Graph, u32)> = vec![
        (Graph::path(4), 8), (Graph::path(5), 16), (Graph::cycle(5), 5), (Graph::cycle(6), 8), (Graph::cycle(7), 11),
        (Graph::complete(5), 5), (Graph::hypercube(3), 8), (Graph::petersen(), 10), (Graph::lemke(), 8),
        (Graph::path(3).product(&Graph::path(3)), 16),
    ];
    let mut fails = 0;
    for (g, want) in &cases {
        let t = Instant::now();
        let mut best = 0;
        let mut worst_root = 0;
        for r in 0..g.n {
            let p = rooted_pebbling_number(g, r, Limits::default()).expect("budget");
            if p.pi > best { best = p.pi; worst_root = r; }
        }
        let ok = best == *want;
        if !ok { fails += 1; }
        log(&format!("{:>8}: pi={best} expected {want} {} (worst root {worst_root}, {:.2}s)", g.name, if ok { "OK" } else { "MISMATCH" }, t.elapsed().as_secs_f64()));
    }
    // Lemke rooted table and the non-2-pebbling witness search are reported by `pi L`.
    // Cross-check the exact solver against exhaustive brute force on every configuration of
    // sizes 5..=8 on L (all roots) and sizes 6..=8 on Q3 and C7.
    for (g, sizes) in [(Graph::lemke(), 5..=8u32), (Graph::hypercube(3), 6..=8), (Graph::cycle(7), 8..=11)] {
        let mut n_cfg = 0u64;
        let mut disagree = 0u64;
        for r in 0..g.n {
            let mut s = Solver::new(&g, r, Limits::default());
            for m in sizes.clone() {
                for_each_config(g.n, r, m, &mut |c| {
                    n_cfg += 1;
                    let fast = match s.solve(c) {
                        Outcome::Solvable(mv) => { assert!(replay(&g, r, c, &mv)); true }
                        Outcome::Unsolvable => false,
                        Outcome::Unknown => panic!("budget"),
                    };
                    if fast != brute_solvable(&g, r, c) { disagree += 1; }
                    true
                });
            }
        }
        if disagree > 0 { fails += 1; }
        log(&format!("{:>8}: solver vs brute force on {n_cfg} configs: {disagree} disagreements", g.name));
    }
    log(&format!("sanity {}", if fails == 0 { "PASS" } else { "FAIL" }));
    if fails > 0 { std::process::exit(1) }
}
