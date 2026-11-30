"""bnbcert 1 -> chunked Lean modules (Tree2 + Good/split_good composition).
Usage: gen_bnb2_chunks.py CERT OUTDIR PREFIX MAXLEAVES_PER_CHUNK MAXLEAVES_PER_MODULE"""
import sys, collections
sys.setrecursionlimit(1000000)
CERT, OUTD, PRE, MCH, MMOD = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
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
def sparse(tok, ln):
    v = [0] * ln
    if tok != "-":
        for t in tok.split():
            i, x = t.split(":"); v[int(i)] = int(x)
    return v
used = set()
# python tree: ('leaf',ys,Z,S) ('split',v,k,L,R) ('solved',q,ms) ('empty',)
def build(nid, lb, ub):
    body = nodes[nid]
    if body.startswith("leaf "):
        y, rest = body[7:].split(" Z "); z, s = rest.split(" S ")
        Y = sparse(y, len(rows)); ys = [(i, yi) for i, yi in enumerate(Y) if yi]; used.update(i for i, _ in ys)
        return ("leaf", ys, sparse(z, 64), sparse(s, 64))
    if body.startswith("cut "):
        qs, rest = body[4:].split(" moves "); mv, kids = rest.split(" kids ")
        q = [tuple(map(int, t.split(":"))) for t in qs.split(";")]
        ms = [tuple(map(int, t.split(">"))) for t in mv.split()]
        kids = [None if t == "-" else int(t) for t in kids.split()]
        parts = []; l2 = lb[:]; emptied = False
        for j, (v, qv) in enumerate(q):
            if kids[j] is None: parts.append((v, qv, ("empty",)))
            else:
                u2 = ub[:]; u2[v] = min(u2[v], qv - 1); parts.append((v, qv, build(kids[j], l2[:], u2)))
            l2[v] = max(l2[v], qv)
            if any(a > b for a, b in zip(l2, ub)): emptied = True; break
        acc = ("empty",) if emptied else ("solved", q, ms)
        for v, qv, sub in reversed(parts): acc = ("split", v, qv - 1, sub, acc)
        return acc
    if body.startswith("split "):
        t = body.split(); v, k, a, b = int(t[1]), int(t[2]), int(t[4]), int(t[5])
        u2 = ub[:]; u2[v] = min(u2[v], k); l2 = lb[:]; l2[v] = max(l2[v], k + 1)
        return ("split", v, k, build(a, lb, u2), build(b, l2, ub))
    raise ValueError(body)
root = build(0, [0] * 64, cap[:])
ix = {i: k for k, i in enumerate(sorted(used))}
L = lambda xs: "[" + ",".join(map(str, xs)) + "]"
P = lambda ps: "[" + ",".join(f"({a},{b})" for a, b in ps) + "]"
def nleaves(t, memo={}):
    k = id(t)
    if k not in memo:
        memo[k] = 1 if t[0] != "split" else nleaves(t[3]) + nleaves(t[4])
    return memo[k]
def lean_tree(t):
    out = []; st = [t]
    # iterative emission to avoid deep recursion in string building
    def rec(t):
        if t[0] == "leaf": return f"(Tree2.leaf {P([(ix[i], y) for i, y in t[1]])} {L(t[2])} {L(t[3])})"
        if t[0] == "solved": return f"(Tree2.solved {P(t[1])} {P(t[2])})"
        if t[0] == "empty": return "Tree2.empty"
        return f"(Tree2.split {t[1]} {t[2]} {rec(t[3])} {rec(t[4])})"
    return rec(t)
chunks = []   # (name, tree, lb, ub)
lists = {}    # name -> list
def lname(lst):
    key = tuple(lst)
    if key not in lists: lists[key] = f"{PRE}_box{len(lists)}"
    return lists[key]
events = []
splits = []   # (thm, lbname, ubname, lbRname, ubLname, v, k, a, b)
def compose(t, lb, ub):
    """returns name of a theorem: Good ... (gs lb) (gs ub)"""
    if t[0] != "split" or nleaves(t) <= MCH:
        name = f"{PRE}_g{len(chunks)}"; chunks.append((name, t, lb[:], ub[:])); events.append(("cast", len(chunks) - 1)); return name + "'"
    v, k = t[1], t[2]
    u2 = ub[:]; u2[v] = min(u2[v], k); l2 = lb[:]; l2[v] = max(l2[v], k + 1)
    a = compose(t[3], lb, u2); b = compose(t[4], l2, ub)
    nm = f"{PRE}_s{len(splits)}"
    splits.append((nm, lname(lb), lname(ub), lname(l2), lname(u2), v, k, a, b)); events.append(("split", len(splits) - 1))
    return nm
zero = [0] * 64
top = compose(root, zero, cap[:])
hdr = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "set_option Elab.async false", "namespace Pebbling"]
# rows module
open(f"{OUTD}/{PRE}_Rows.lean", "w").write("\n".join(["import LemkeSquare.BnB2"] + hdr + [
    f"def {PRE}_rows : List Row := [" + ",\n  ".join(f"⟨{L(rows[i][0])}, {L(rows[i][1])}, {sum(rows[i][1])}⟩" for i in sorted(used)) + "]",
    f"theorem {PRE}_rowsok : rowsOk lsqAdj 64 {r} {PRE}_rows = true := by decide +kernel", "end Pebbling"]) + "\n")
# chunk modules
mods = []; cur = []; curn = 0
for c in chunks:
    if cur and curn + nleaves(c[1]) > MMOD: mods.append(cur); cur = []; curn = 0
    cur.append(c); curn += nleaves(c[1])
if cur: mods.append(cur)
for mi, cs in enumerate(mods):
    txt = [f"import LemkeSquare.{PRE}_Rows"] + hdr
    for name, t, lb, ub in cs:
        txt += [f"def {name}_lb : List Nat := {L(lb)}", f"def {name}_ub : List Nat := {L(ub)}",
                f"def {name}_t : Tree2 := {lean_tree(t)}",
                f"theorem {name} : Good lsqAdj 64 {r} {T} (gs {name}_lb) (gs {name}_ub) :=",
                f"  Tree2.good lsqAdj 64 {r} {T} {K} {PRE}_rows {PRE}_rowsok {name}_t (gs {name}_lb) (gs {name}_ub) (by decide +kernel)"]
    txt.append("end Pebbling")
    open(f"{OUTD}/{PRE}_M{mi}.lean", "w").write("\n".join(txt) + "\n")
# top modules: post-order declarations chopped into a chain of modules
ab = f"{r//8}_{r%8}"
SEG = int(sys.argv[6]) if len(sys.argv) > 6 else 1200
chunk_mod = {}
for mi, cs in enumerate(mods):
    for c in cs: chunk_mod[c[0]] = mi
box_lists = {nm: list(key) for key, nm in lists.items()}
defined = set(); segs = [events[i:i + SEG] for i in range(0, len(events), SEG)]
for si, seg in enumerate(segs):
    imps = set(); body = []
    def need(nm):
        if nm not in defined: defined.add(nm); body.append(f"def {nm} : List Nat := {L(box_lists[nm])}")
    for kind, idx in seg:
        if kind == "cast":
            name, t, lb, ub = chunks[idx]; imps.add(chunk_mod[name]); need(lname(lb)); need(lname(ub))
            body.append(f"theorem {name}' : Good lsqAdj 64 {r} {T} (gs {lname(lb)}) (gs {lname(ub)}) := {name}")
        else:
            nm, lbn, ubn, lbrn, ubln, v, k, a, b = splits[idx]
            for x in (lbn, ubn, lbrn, ubln): need(x)
            body.append(f"theorem {nm} : Good lsqAdj 64 {r} {T} (gs {lbn}) (gs {ubn}) :=\n  split_good (lb := {lbn}) (ub := {ubn}) (lbR := {lbrn}) (ubL := {ubln}) (v := {v}) (k := {k}) (by decide +kernel) {a} {b}")
    head = ([f"import LemkeSquare.{PRE}_T{si-1}"] if si else [f"import LemkeSquare.{PRE}_Rows"]) + [f"import LemkeSquare.{PRE}_M{m}" for m in sorted(imps)]
    open(f"{OUTD}/{PRE}_T{si}.lean", "w").write("\n".join(head + hdr + body + ["end Pebbling"]) + "\n")
txt = [f"import LemkeSquare.{PRE}_T{len(segs)-1}"] + hdr
txt += [f"def {PRE}_cap : List Nat := {L(cap)}",
        f"def {PRE}_towers : List (List (Nat × Nat)) := [" + ",".join(P(tower(v)) if v != r else "[]" for v in range(64)) + "]",
        f"theorem {PRE}_caps : capsOk lsqAdj 64 {r} {PRE}_cap {PRE}_towers = true := by decide +kernel",
        f"theorem {PRE}_top : Good lsqAdj 64 {r} {T} (gs (List.replicate 64 0)) (gs {PRE}_cap) := {top}",
        f"theorem root_{ab}_le_{T} : ∀ c : Nat → Nat, {T} ≤ sumTo 64 c → Solvable lsqAdj {r} c :=",
        f"  good_final {PRE}_caps (by decide +kernel) {PRE}_top",
        f"#print axioms root_{ab}_le_{T}", "end Pebbling"]
open(f"{OUTD}/{PRE}_Top.lean", "w").write("\n".join(txt) + "\n")
print(f"rows {len(used)} chunks {len(chunks)} modules {len(mods)} leaves {nleaves(root)} boxes {len(lists)} topsegs {len(segs)}")
