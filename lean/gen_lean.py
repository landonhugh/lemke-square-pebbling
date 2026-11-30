import sys, glob, re
def parse(path):
    toks=[t for l in open(path) for t in l.split('#')[0].split()]
    i=0; root=den=None; S=[]
    while i<len(toks):
        k=toks[i]; i+=1
        if k=="graph": i+=1
        elif k=="root": root=int(toks[i]); i+=1
        elif k=="den": den=int(toks[i]); i+=1
        elif k=="strategy":
            a=int(toks[i]); i+=1; assert toks[i]=="parent"; i+=1
            par=[max(0,int(x)) for x in toks[i:i+64]]; i+=64; assert toks[i]=="weight"; i+=1
            w=[int(x) for x in toks[i:i+64]]; i+=64
            # trim trailing zeros of w (getD default 0) to shrink terms
            while w and w[-1]==0: w.pop()
            S.append((a,par,w))
    return root,den,S
def cert_lean(name,path):
    root,den,S=parse(path)
    body=",\n    ".join("{ alpha := %d, par := [%s], w := [%s] }"%(a,",".join(map(str,p)),",".join(map(str,w))) for a,p,w in S)
    return f"def {name} : Cert := {{ n := 64, r := {root}, den := {den}, strats := [\n    {body}] }}\n", root
lib=open('Pebbling.lean').read().replace("end Pebbling\n","")
head='''
/-! ## The Lemke square L □ L (FPY labelling; vertex (a,b) is 8a+b) -/
def lemkeEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(1,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
def lemkeAdj (a b : Nat) : Bool := lemkeEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
/-- Cartesian product adjacency on 64 vertices. -/
def lsqAdj (x y : Nat) : Bool :=
  decide (x < 64) && decide (y < 64) &&
  ((x / 8 == y / 8 && lemkeAdj (x % 8) (y % 8)) || (x % 8 == y % 8 && lemkeAdj (x / 8) (y / 8)))
'''
mode=sys.argv[1]
out=lib+head
if mode=="fpy":
    d,r=cert_lean("certFPY00","../certs/FPY_LxL_root_0_0.txt"); out+=d
    out+='''
theorem certFPY00_check : certFPY00.check lsqAdj = true := by decide +kernel
theorem certFPY00_bound : certFPY00.bound = 95 := by decide +kernel
/-- Flocco–Pulaj–Yerger's bound at the hard root, kernel-checked: π(L□L, (v1,v1)) ≤ 96. -/
theorem lemke_square_root00 : ∀ c : Nat → Nat, 95 < sumTo 64 c → Solvable lsqAdj 0 c :=
  fun c h => Cert.sound lsqAdj certFPY00 certFPY00_check c (certFPY00_bound ▸ h)
#print axioms lemke_square_root00
end Pebbling
'''
else:
    names=[]
    for a in range(8):
        for b in range(8):
            d,r=cert_lean(f"cert_{a}_{b}",f"../certs/LxL_root_{a}_{b}.txt"); assert r==8*a+b; out+=d; names.append((r,f"cert_{a}_{b}"))
    out+="\ndef allCerts : List Cert := [%s]\n"%(", ".join(n for _,n in names))
    out+='''
/-- Every certificate checks, covers the root it names, and has bound ≤ 95. -/
def allOk : Bool := (List.range 64).all (fun r => allCerts.any (fun c => c.r == r && c.n == 64 && c.check lsqAdj && decide (c.bound ≤ 95)))
theorem allOk_true : allOk = true := by decide +kernel

/-- **π(L □ L) ≤ 96**, kernel-checked from column-generation certificates. -/
theorem lemke_square_le_96 : ∀ r, r < 64 → ∀ c : Nat → Nat, 95 < sumTo 64 c → Solvable lsqAdj r c := by
  intro r hr c h
  have := allOk_true
  simp only [allOk, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨ct, -, ⟨⟨⟨hr', hn⟩, hck⟩, hb⟩⟩ := this r hr
  subst hr'
  exact Cert.sound lsqAdj ct hck c (by rw [hn]; omega)
#print axioms lemke_square_le_96
end Pebbling
'''
open(sys.argv[2],'w').write(out); print("wrote",sys.argv[2],len(out))
