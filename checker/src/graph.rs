use std::collections::VecDeque;

/// Simple undirected graph on vertices 0..n (n <= 64 for the solver).
#[derive(Clone, Debug)]
pub struct Graph {
    pub n: usize,
    pub adj: Vec<Vec<usize>>,
    pub name: String,
}

/// Lemke graph L, labelled as in Flocco–Pulaj–Yerger (github.com/dominicflocco/Graph_Pebbling).
/// Isomorphic to Wood's L0 (arXiv 2411.19314). Vertex 0 is v1 (the hard root).
pub const LEMKE_EDGES: [(usize, usize); 13] = [
    (0, 1), (0, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7), (6, 7),
];

impl Graph {
    pub fn from_edges(n: usize, edges: &[(usize, usize)], name: &str) -> Graph {
        let mut adj = vec![Vec::new(); n];
        for &(u, v) in edges {
            assert!(u < n && v < n && u != v, "bad edge {u}-{v}");
            if !adj[u].contains(&v) {
                adj[u].push(v);
                adj[v].push(u);
            }
        }
        for a in adj.iter_mut() {
            a.sort_unstable();
        }
        Graph { n, adj, name: name.to_string() }
    }
    pub fn has_edge(&self, u: usize, v: usize) -> bool {
        self.adj[u].binary_search(&v).is_ok()
    }
    pub fn edges(&self) -> Vec<(usize, usize)> {
        let mut e = Vec::new();
        for u in 0..self.n {
            for &v in &self.adj[u] {
                if u < v {
                    e.push((u, v));
                }
            }
        }
        e
    }
    pub fn dist_from(&self, r: usize) -> Vec<u32> {
        let mut d = vec![u32::MAX; self.n];
        let mut q = VecDeque::new();
        d[r] = 0;
        q.push_back(r);
        while let Some(u) = q.pop_front() {
            for &v in &self.adj[u] {
                if d[v] == u32::MAX {
                    d[v] = d[u] + 1;
                    q.push_back(v);
                }
            }
        }
        d
    }
    pub fn is_connected(&self) -> bool {
        self.n == 0 || self.dist_from(0).iter().all(|&x| x != u32::MAX)
    }
    /// Cartesian product; vertex (a, b) is a * other.n + b.
    pub fn product(&self, other: &Graph) -> Graph {
        let m = other.n;
        let mut e = Vec::new();
        for a in 0..self.n {
            for (u, v) in other.edges() {
                e.push((a * m + u, a * m + v));
            }
        }
        for b in 0..m {
            for (u, v) in self.edges() {
                e.push((u * m + b, v * m + b));
            }
        }
        Graph::from_edges(self.n * m, &e, &format!("{}x{}", self.name, other.name))
    }
    pub fn path(n: usize) -> Graph {
        let e: Vec<_> = (1..n).map(|i| (i - 1, i)).collect();
        Graph::from_edges(n, &e, &format!("P{n}"))
    }
    pub fn cycle(n: usize) -> Graph {
        let e: Vec<_> = (0..n).map(|i| (i, (i + 1) % n)).collect();
        Graph::from_edges(n, &e, &format!("C{n}"))
    }
    pub fn complete(n: usize) -> Graph {
        let mut e = Vec::new();
        for u in 0..n {
            for v in u + 1..n {
                e.push((u, v));
            }
        }
        Graph::from_edges(n, &e, &format!("K{n}"))
    }
    pub fn hypercube(d: usize) -> Graph {
        let n = 1 << d;
        let mut e = Vec::new();
        for u in 0..n {
            for b in 0..d {
                let v = u ^ (1 << b);
                if u < v {
                    e.push((u, v));
                }
            }
        }
        Graph::from_edges(n, &e, &format!("Q{d}"))
    }
    pub fn petersen() -> Graph {
        let mut e = Vec::new();
        for i in 0..5 {
            e.push((i, (i + 1) % 5));
            e.push((i, i + 5));
            e.push((5 + i, 5 + (i + 2) % 5));
        }
        Graph::from_edges(10, &e, "Petersen")
    }
    pub fn lemke() -> Graph {
        Graph::from_edges(8, &LEMKE_EDGES, "L")
    }
    pub fn lemke_square() -> Graph {
        let l = Graph::lemke();
        let mut g = l.product(&l);
        g.name = "LxL".into();
        g
    }
    pub fn by_name(s: &str) -> Option<Graph> {
        let num = |p: &str| s.strip_prefix(p).and_then(|t| t.parse::<usize>().ok());
        Some(match s {
            "L" | "lemke" => Graph::lemke(),
            "LxL" | "lemke2" => Graph::lemke_square(),
            "petersen" => Graph::petersen(),
            "LxK2" => Graph::lemke().product(&Graph::complete(2)),
            "P3xP3" => Graph::path(3).product(&Graph::path(3)),
            _ => {
                if let Some(k) = num("P") { Graph::path(k) }
                else if let Some(k) = num("C") { Graph::cycle(k) }
                else if let Some(k) = num("K") { Graph::complete(k) }
                else if let Some(k) = num("Q") { Graph::hypercube(k) }
                else { return None }
            }
        })
    }
}
