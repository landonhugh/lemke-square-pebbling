"""bnbcert 1 text -> Lean module proving  ∀ c, T ≤ |c| → Solvable lsqAdj r c  via Pebbling.bnb_sound."""
import sys, collections
CERT, MOD = sys.argv[1], sys.argv[2]
kv = {}; rows = []; nodes = {}
for line in open(CERT):
    line = line.rstrip("\n"); key, _, rest = line.partition(" ")
    if key == "row":
        p, w = rest.split(" | "); rows.append(([max(0, int(x)) for x in p.split()], [int(x) for x in w.split()]))
    elif key == "node":
        nid, _, body = rest.partition(" "); nodes[int(nid)] = body
    else: kv[key] = rest
r = int(kv["root"]); T = int(kv["target"]); K = int(kv["K"]); cap = [int(x) for x in kv["caps"].split()]
E = [(0,1),(0,2),(1,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
la = collections.defaultdict(set)
for a, b in E: la[a].add(b); la[b].add(a)
adj = {x: [y for y in range(64) if (x//8 == y//8 and y % 8 in la[x % 8]) or (x % 8 == y % 8 and y//8 in la[x//8])] for x in range(64)}
par = {r: None}; dq = collections.deque([r])
while dq:
    x = dq.popleft()
    for y in adj[x]:
        if y not in par: par[y] = x; dq.append(y)
def tower(v):
    path = [v]
    while path[-1] != r: path.append(par[path[-1]])
    cnt = cap[v] + 1; ms = []
    for a, b in zip(path, path[1:]):
        ms += [(a, b)] * (cnt // 2); cnt //= 2
    assert cnt >= 1
    return ms
L = lambda xs: "[" + ",".join(map(str, xs)) + "]"
P = lambda ps: "[" + ",".join(f"({a},{b})" for a, b in ps) + "]"
used = set()
def sparse(tok, ln):
    v = [0] * ln
    if tok != "-":
        for t in tok.split():
            i, x = t.split(":"); v[int(i)] = int(x)
    return v
def tree(nid, lb, ub):
    body = nodes[nid]
    if body.startswith("leaf "):
        y, rest = body[7:].split(" Z "); z, s = rest.split(" S ")
        Y = sparse(y, len(rows)); Z = sparse(z, 64); S = sparse(s, 64)
        for i, yi in enumerate(Y):
            if yi: used.add(i)
        st = "[" + ",".join(f"(RIX{i},{yi})" for i, yi in enumerate(Y) if yi) + "]"
        return f"(.leaf {st} {L(Z)} {L(S)})"
    if body.startswith("cut "):
        qs, rest = body[4:].split(" moves "); mv, kids = rest.split(" kids ")
        q = [tuple(map(int, t.split(":"))) for t in qs.split(";")]
        ms = [tuple(map(int, t.split(">"))) for t in mv.split()]
        kids = [None if t == "-" else int(t) for t in kids.split()]
        parts = []; l2 = lb[:]; emptied = False
        for j, (v, qv) in enumerate(q):
            if kids[j] is None: parts.append((v, qv, ".empty"))
            else:
                u2 = ub[:]; u2[v] = min(u2[v], qv - 1); parts.append((v, qv, tree(kids[j], l2[:], u2)))
            l2[v] = max(l2[v], qv)
            if any(a > b for a, b in zip(l2, ub)): emptied = True; break
        acc = ".empty" if emptied else f"(.solved {P(q)} {P(ms)})"
        for v, qv, sub in reversed(parts): acc = f"(.split {v} {qv-1} {sub} {acc})"
        return acc
    if body.startswith("split "):
        t = body.split(); v, k, a, b = int(t[1]), int(t[2]), int(t[4]), int(t[5])
        u2 = ub[:]; u2[v] = min(u2[v], k); l2 = lb[:]; l2[v] = max(l2[v], k + 1)
        return f"(.split {v} {k} {tree(a, lb, u2)} {tree(b, l2, ub)})"
    raise ValueError(body)
tr = tree(0, [0] * 64, cap[:])
ab = f"{r//8}_{r%8}"; pre = f"c{ab}T{T}"
ix = {i: k for k, i in enumerate(sorted(used))}
import re as _re
tr = _re.sub(r"RIX(\d+)", lambda m: str(ix[int(m.group(1))]), tr)
out = ["import LemkeSquare.BnB2", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "namespace Pebbling",
       f"/-! Root ({r//8},{r%8}) of L□L: every configuration of {T} pebbles is solvable (from {CERT.split('/')[-1]}). -/"]
out.append(f"def {pre}_rows : List Row := [" + ",\n  ".join(f"⟨{L(rows[i][0])}, {L(rows[i][1])}, {sum(rows[i][1])}⟩" for i in sorted(used)) + "]")
out += [f"def {pre}_cap : List Nat := {L(cap)}",
        f"def {pre}_towers : List (List (Nat × Nat)) := [" + ",".join(P(tower(v)) if v != r else "[]" for v in range(64)) + "]",
        f"def {pre}_tree : Tree2 := {tr.replace('(.leaf', '(Tree2.leaf').replace('(.split', '(Tree2.split').replace('(.solved', '(Tree2.solved').replace('.empty', 'Tree2.empty')}",
        f"theorem {pre}_caps : capsOk lsqAdj 64 {r} {pre}_cap {pre}_towers = true := by decide +kernel",
        f"theorem {pre}_rowsok : rowsOk lsqAdj 64 {r} {pre}_rows = true := by decide +kernel",
        f"theorem {pre}_check : {pre}_tree.check lsqAdj 64 {r} {T} {K} {pre}_rows (fun _ => 0) (gs {pre}_cap) = true := by decide +kernel",
        f"theorem root_{ab}_le_{T} : ∀ c : Nat → Nat, {T} ≤ sumTo 64 c → Solvable lsqAdj {r} c :=",
        f"  bnb2_sound lsqAdj 64 {r} {T} {K} {pre}_cap {pre}_towers {pre}_rows {pre}_tree {pre}_caps {pre}_rowsok {pre}_check",
        "end Pebbling"]
open(MOD, "w").write("\n".join(out) + "\n")
print(MOD, "rows used", len(used))
