/-!
# Pebbling: Weight Function Lemma and exact certificate checking (core Lean 4, no Mathlib)

Companion to the pebbling-rs certificate checker. Lean v4.33.1; no `native_decide`.

* `Reach adj c d`: `d` is reachable from `c` by pebbling moves (remove 2 at `u`, add 1 at an
  adjacent `v`).
* `wfl`: Hurlbert's Weight Function Lemma, in the parent-map form: if every vertex `v` with
  positive weight has an adjacent "parent" `p v` with `p v = r` or `w (p v) ≥ 2 w v`, then
  `w·C > w·1` implies `C` is `r`-solvable. (No tree or geodesic assumption is needed.)
* `Cert.check`: a Boolean checker for LP certificates; `Cert.sound` turns `check = true` into
  `∀ C, B / D < |C| → Solvable`, i.e. `π(G, r) ≤ B / D + 1`.
-/
namespace Pebbling

/-- `sumTo n f = f 0 + ... + f (n-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sumTo_congr {f g : Nat → Nat} : ∀ n, (∀ x, x < n → f x = g x) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr k (fun x hx => h x (by omega)), h k (by omega)]

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ x, x < n → f x ≤ g x) → sumTo n f ≤ sumTo n g
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    simp only [sumTo]
    exact Nat.add_le_add (sumTo_le k (fun x hx => h x (by omega))) (h k (by omega))

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo n (fun x => f x + g x) = sumTo n f + sumTo n g
  | 0 => rfl
  | k + 1 => by simp only [sumTo]; rw [sumTo_add f g k]; omega

theorem sumTo_mul (a : Nat) (f : Nat → Nat) : ∀ n, sumTo n (fun x => a * f x) = a * sumTo n f
  | 0 => by simp [sumTo]
  | k + 1 => by simp only [sumTo]; rw [sumTo_mul a f k, Nat.mul_add]

/-- Changing a function at one point `u < n`. -/
theorem sumTo_point {f g : Nat → Nat} {u : Nat} (hfg : ∀ x, x ≠ u → f x = g x) :
    ∀ n, u < n → sumTo n f + g u = sumTo n g + f u
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [sumTo]
    by_cases hk : k = u
    · subst hk
      rw [sumTo_congr k (fun x hx => hfg x (by omega))]
      omega
    · have ih := sumTo_point hfg k (by omega)
      rw [hfg k hk]
      omega

def upd (c : Nat → Nat) (u k : Nat) : Nat → Nat := fun x => if x = u then k else c x

/-- One pebbling move from `u` to `v`. -/
def move (c : Nat → Nat) (u v : Nat) : Nat → Nat := upd (upd c u (c u - 2)) v (c v + 1)

inductive Reach (adj : Nat → Nat → Bool) : (Nat → Nat) → (Nat → Nat) → Prop
  | refl (c) : Reach adj c c
  | step (c d : Nat → Nat) (u v : Nat) : adj u v = true → 2 ≤ c u → u ≠ v →
      Reach adj (move c u v) d → Reach adj c d

def Solvable (adj : Nat → Nat → Bool) (r : Nat) (c : Nat → Nat) : Prop :=
  ∃ d, Reach adj c d ∧ 1 ≤ d r

theorem move_at_v (c : Nat → Nat) {u v : Nat} : move c u v v = c v + 1 := by
  simp [move, upd]

theorem move_at_u (c : Nat → Nat) {u v : Nat} (h : u ≠ v) : move c u v u = c u - 2 := by
  simp [move, upd, h]

theorem move_other (c : Nat → Nat) {u v x : Nat} (hu : x ≠ u) (hv : x ≠ v) : move c u v x = c x := by
  simp [move, upd, hu, hv]

/-- Weighted sum after a move: `S(f·c') + 2 f u = S(f·c) + f v`. -/
theorem sumTo_move (f c : Nat → Nat) {u v n : Nat} (huv : u ≠ v) (hu2 : 2 ≤ c u)
    (hun : u < n) (hvn : v < n) :
    sumTo n (fun x => f x * move c u v x) + 2 * f u = sumTo n (fun x => f x * c x) + f v := by
  -- intermediate configuration: only u changed
  let c1 := upd c u (c u - 2)
  have h1 := sumTo_point (f := fun x => f x * c1 x) (g := fun x => f x * c x) (u := u)
    (fun x hx => by simp [c1, upd, hx]) n hun
  have h2 := sumTo_point (f := fun x => f x * move c u v x) (g := fun x => f x * c1 x) (u := v)
    (fun x hx => by simp [move, c1, upd, hx]) n hvn
  have e1 : c1 u = c u - 2 := by simp [c1, upd]
  have e2 : c1 v = c v := by simp [c1, upd, Ne.symm huv]
  have e3 : move c u v v = c v + 1 := move_at_v c
  simp only [e1, e2, e3] at h1 h2
  have m1 : f u * c u = f u * (c u - 2) + 2 * f u := by
    have : c u = (c u - 2) + 2 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_comm (f u) 2]
  have m2 : f v * (c v + 1) = f v * c v + f v := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- If `w·C > w·1` then some positive-weight vertex holds two pebbles. -/
theorem exists_two (w c : Nat → Nat) :
    ∀ n, sumTo n w < sumTo n (fun x => w x * c x) → ∃ v, v < n ∧ 0 < w v ∧ 2 ≤ c v
  | 0, h => absurd h (Nat.lt_irrefl _)
  | k + 1, h => by
    simp only [sumTo] at h
    by_cases hk : 0 < w k ∧ 2 ≤ c k
    · exact ⟨k, by omega, hk⟩
    · have hle : w k * c k ≤ w k := by
        by_cases hw : w k = 0
        · simp [hw]
        · have hc : c k = 0 ∨ c k = 1 := by omega
          rcases hc with hc | hc <;> simp [hc]
      have ⟨v, hv, hv2⟩ := exists_two w c k (by omega)
      exact ⟨v, by omega, hv2⟩

/-- **Weight Function Lemma** (parent-map form). -/
theorem wfl (adj : Nat → Nat → Bool) (n r : Nat) (p w : Nat → Nat)
    (hr : w r = 0)
    (hpar : ∀ v, 0 < w v → adj v (p v) = true ∧ p v < n ∧ (p v = r ∨ 2 * w v ≤ w (p v))) :
    ∀ c : Nat → Nat, sumTo n w < sumTo n (fun x => w x * c x) → Solvable adj r c := by
  suffices H : ∀ k (c : Nat → Nat), sumTo n c ≤ k →
      sumTo n w < sumTo n (fun x => w x * c x) → Solvable adj r c from
    fun c h => H _ c (Nat.le_refl _) h
  intro k
  induction k with
  | zero =>
    intro c hk h
    have ⟨v, hv, hw, h2⟩ := exists_two w c n h
    -- a vertex with 2 pebbles contributes to sumTo n c
    have : c v ≤ sumTo n c := by
      have := sumTo_point (f := c) (g := upd c v 0) (u := v) (fun x hx => by simp [upd, hx]) n hv
      simp [upd] at this; omega
    omega
  | succ k ih =>
    intro c hk h
    have ⟨v, hv, hw, h2⟩ := exists_two w c n h
    have ⟨hadj, hpn, hcase⟩ := hpar v hw
    have hvr : v ≠ r := by intro e; subst e; omega
    have hpv : p v ≠ v := by
      intro e; rcases hcase with e' | e'
      · exact hvr (e ▸ e')
      · rw [e] at e'; omega
    by_cases hpr : p v = r
    · refine ⟨move c v (p v), Reach.step _ _ v (p v) hadj h2 (Ne.symm hpv) (Reach.refl _), ?_⟩
      rw [← hpr, move_at_v]; omega
    · have hcase' : 2 * w v ≤ w (p v) := by rcases hcase with e | e; exact absurd e hpr; exact e
      have hs := sumTo_move (fun _ => 1) c (Ne.symm hpv) h2 hv hpn
      have hws := sumTo_move w c (Ne.symm hpv) h2 hv hpn
      simp only [Nat.one_mul] at hs
      have hs' : sumTo n (move c v (p v)) + 2 * 1 = sumTo n c + 1 := hs
      have ⟨d, hd, hdr⟩ := ih (move c v (p v)) (by omega) (by omega)
      exact ⟨d, Reach.step _ _ v (p v) hadj h2 (Ne.symm hpv) hd, hdr⟩

/-! ## Certificates -/

structure Strat where
  alpha : Nat
  par : List Nat
  w : List Nat

structure Cert where
  n : Nat
  r : Nat
  den : Nat
  strats : List Strat

def Strat.wf (s : Strat) : Nat → Nat := fun v => s.w.getD v 0
def Strat.pf (s : Strat) : Nat → Nat := fun v => s.par.getD v 0

/-- Local strategy check over all `v < n`, plus support inside `0..n-1`. -/
def Strat.ok (adj : Nat → Nat → Bool) (n r : Nat) (s : Strat) : Bool :=
  s.wf r == 0 && decide (s.w.length ≤ n) &&
  (List.range n).all (fun v => s.wf v == 0 ||
    (adj v (s.pf v) && decide (s.pf v < n) && (s.pf v == r || decide (2 * s.wf v ≤ s.wf (s.pf v)))))

def coverAt (ss : List Strat) (v : Nat) : Nat := (ss.map (fun s => s.alpha * s.wf v)).foldr (· + ·) 0
def boundNum (n : Nat) (ss : List Strat) : Nat := (ss.map (fun s => s.alpha * sumTo n s.wf)).foldr (· + ·) 0

def Cert.check (adj : Nat → Nat → Bool) (c : Cert) : Bool :=
  decide (0 < c.den) && decide (c.r < c.n) && c.strats.all (Strat.ok adj c.n c.r) &&
  (List.range c.n).all (fun v => v == c.r || decide (c.den ≤ coverAt c.strats v))

def Cert.bound (c : Cert) : Nat := boundNum c.n c.strats / c.den

theorem getD_eq_zero_of_len {l : List Nat} {v : Nat} (h : l.length ≤ v) : l.getD v 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

theorem Strat.ok_spec {adj : Nat → Nat → Bool} {n r : Nat} {s : Strat} (h : s.ok adj n r = true) :
    s.wf r = 0 ∧ ∀ v, 0 < s.wf v →
      adj v (s.pf v) = true ∧ s.pf v < n ∧ (s.pf v = r ∨ 2 * s.wf v ≤ s.wf (s.pf v)) := by
  simp only [Strat.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨h0, hlen⟩, hall⟩ := h
  refine ⟨h0, fun v hv => ?_⟩
  have hvn : v < n := by
    apply Classical.byContradiction; intro hc
    have : s.wf v = 0 := getD_eq_zero_of_len (by omega)
    omega
  have := hall v hvn
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h1 | ⟨⟨h2, h3⟩, h4⟩
  · omega
  · exact ⟨h2, h3, h4⟩

/-- Unsolvable configurations obey every strategy inequality. -/
theorem strat_ineq {adj : Nat → Nat → Bool} {n r : Nat} {s : Strat} (h : s.ok adj n r = true)
    (c : Nat → Nat) (hc : ¬ Solvable adj r c) :
    sumTo n (fun x => s.wf x * c x) ≤ sumTo n s.wf := by
  have ⟨h0, hp⟩ := Strat.ok_spec h
  apply Classical.byContradiction; intro hlt
  exact hc (wfl adj n r s.pf s.wf h0 hp c (by omega))

theorem sum_strats (n : Nat) (c : Nat → Nat) : ∀ ss : List Strat,
    sumTo n (fun x => coverAt ss x * c x) =
      (ss.map (fun s => s.alpha * sumTo n (fun x => s.wf x * c x))).foldr (· + ·) 0
  | [] => by
    simp only [coverAt, List.map_nil, List.foldr_nil, Nat.zero_mul]
    exact (sumTo_congr (g := fun _ => 0) n (fun _ _ => rfl)).trans (by
      induction n with
      | zero => rfl
      | succ k ih => simp only [sumTo]; omega)
  | s :: ss => by
    have ih := sum_strats n c ss
    simp only [coverAt, List.map_cons, List.foldr_cons] at ih ⊢
    rw [← ih, ← sumTo_mul, ← sumTo_add]
    apply sumTo_congr; intro x _
    rw [Nat.add_mul, Nat.mul_assoc]

theorem sum_le_bound {adj : Nat → Nat → Bool} {n r : Nat} (c : Nat → Nat) (hc : ¬ Solvable adj r c) :
    ∀ ss : List Strat, ss.all (Strat.ok adj n r) = true →
      (ss.map (fun s => s.alpha * sumTo n (fun x => s.wf x * c x))).foldr (· + ·) 0 ≤ boundNum n ss
  | [] => fun _ => by simp [boundNum]
  | s :: ss => fun h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := sum_le_bound c hc ss h.2
    simp only [boundNum, List.map_cons, List.foldr_cons] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (strat_ineq h.1 c hc)) ih

/-- **Certificate soundness**: a checked certificate proves `π(G, r) ≤ bound + 1`. -/
theorem Cert.sound (adj : Nat → Nat → Bool) (ct : Cert) (h : ct.check adj = true) :
    ∀ c : Nat → Nat, ct.bound < sumTo ct.n c → Solvable adj ct.r c := by
  intro c hb
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hden, hrn⟩, hok⟩, hcov⟩ := h
  apply Classical.byContradiction; intro hns
  by_cases hr0 : c ct.r = 0
  · have hmain : ct.den * sumTo ct.n c ≤ boundNum ct.n ct.strats := by
      rw [← sumTo_mul]
      refine Nat.le_trans (sumTo_le ct.n (g := fun x => coverAt ct.strats x * c x) ?_) ?_
      · intro x hx
        rcases hcov x hx with e | e
        · subst e; simp [hr0]
        · exact Nat.mul_le_mul_right _ e
      · rw [sum_strats]
        exact sum_le_bound c hns ct.strats (List.all_eq_true.mpr hok)
    have : boundNum ct.n ct.strats / ct.den < sumTo ct.n c := hb
    have := (Nat.div_lt_iff_lt_mul hden).mp this
    rw [Nat.mul_comm] at this
    omega
  · exact hns ⟨c, Reach.refl _, by omega⟩


/-! ## The Lemke square L □ L (FPY labelling; vertex (a,b) is 8a+b) -/
def lemkeEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(1,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
def lemkeAdj (a b : Nat) : Bool := lemkeEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
/-- Cartesian product adjacency on 64 vertices. -/
def lsqAdj (x y : Nat) : Bool :=
  decide (x < 64) && decide (y < 64) &&
  ((x / 8 == y / 8 && lemkeAdj (x % 8) (y % 8)) || (x % 8 == y % 8 && lemkeAdj (x / 8) (y / 8)))
def certFPY00 : Cert := { n := 64, r := 0, den := 1280, strats := [
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,2,13,10,10,10,14,0,0,0,0,0,0,0,0,0,0,10,28,12,13,14,29,0,0,0,0,28,29,0,36,0,0,26,0,28,0,30,46,0,0,0,54,28,29,30,31,0,0,0,62,52,29,30,62], w := [0,0,2560,0,0,0,0,0,0,0,1280,120,640,640,640,96,0,0,0,0,0,0,0,0,0,0,576,96,320,320,320,160,0,0,0,0,160,144,0,80,0,0,240,0,160,0,160,80,0,0,0,80,160,88,160,80,0,0,0,64,80,160,160,80] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,25,27,0,0,0,0,25,0,0,0,0,0,0,0,0,0,27,0,43,43,43,0,0,0,0,0,0,0,0,0,0,0,27,0,0,59,59], w := [0,2048,0,0,0,0,0,0,0,1024,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,512,0,256,96,0,0,0,0,64,0,0,0,0,0,0,0,0,0,128,0,64,64,64,0,0,0,0,0,0,0,0,0,0,0,128,0,0,64,64] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,32,32,33,35,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,32,0,34,35,59,0,0,59], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2048,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1024,512,192,256,128,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,128,0,64,128,64,0,0,64] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,18,0,18,47,0,0,0,0,44,0,46,0,0,0,0,0,0,0,22,0,0,0,18,46,20,47,22,46,0,0,18,0,20,50,22,52,0,0,0,43,52,0,0,55], w := [0,0,2304,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1152,0,576,0,576,64,0,0,0,0,64,0,144,0,0,0,0,0,0,0,288,0,0,0,144,128,288,64,288,144,0,0,480,0,288,64,192,144,0,0,0,64,144,0,0,72] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,0,47,0,57,0,0,0,0,0,0,16,40,40,41,42,42,42,44,0,0,0,0,0,0,62,0,0,41,42,0,44,45,46,62], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3584,0,0,0,0,0,224,0,0,0,0,0,0,0,0,112,0,64,0,0,0,0,0,0,1792,640,896,80,448,448,448,224,0,0,0,0,0,0,64,0,0,320,320,0,200,224,224,112] },
    { alpha := 1, par := [0,0,0,0,0,0,2,6,0,0,0,0,0,0,6,7,0,0,0,0,0,0,0,7,0,0,0,0,0,0,14,15,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,23,0,0,0,55,0,0,30,23,0,0,62,0,0,0,30,55], w := [0,0,3072,0,0,0,1536,768,0,0,0,0,0,0,640,384,0,0,0,0,0,0,0,384,0,0,0,0,0,0,320,192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,64,0,0,160,192,0,0,64,0,0,0,144,96] },
    { alpha := 1, par := [0,0,0,0,2,0,0,4,0,0,0,0,0,0,0,7,0,0,0,0,4,0,0,20,0,0,0,0,52,0,0,55,0,0,0,36,20,0,0,23,0,0,0,47,0,47,47,23,0,0,0,0,20,0,55,23,0,0,0,35,36,0,0,60], w := [0,0,2048,0,1024,0,0,384,0,0,0,0,0,0,0,192,0,0,0,0,512,0,0,256,0,0,0,0,64,0,0,64,0,0,0,128,256,0,0,128,0,0,0,64,0,64,64,128,0,0,0,0,256,0,64,128,0,0,0,64,128,0,0,64] },
    { alpha := 1, par := [0,0,0,1,0,0,0,0,0,0,0,3,0,0,0,11,0,0,0,3,0,0,0,19,0,0,0,11,0,27,0,27,0,0,0,19,35,39,35,35,0,0,0,19,43,0,0,44,0,0,0,19,51,51,0,51,0,0,0,51,52,0,0,39], w := [0,2816,0,1408,0,0,0,0,0,0,0,648,0,0,0,288,0,0,0,704,0,0,0,128,0,0,0,288,0,144,0,128,0,0,0,352,96,64,112,176,0,0,0,352,176,0,0,64,0,0,0,352,176,104,0,144,0,0,0,176,88,0,0,88] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,19,0,0,0,41,0,35,0,0,54,55,0,17,0,33,35,35,35,38,0,17,0,41,43,0,43,43,0,17,0,49,0,51,51,51,0,49,0,43,36,53,59,55], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2560,1280,0,576,0,240,0,0,0,120,0,96,0,0,80,64,0,640,0,320,160,160,160,80,0,640,0,320,144,0,88,160,0,640,0,320,0,160,160,160,0,96,0,160,80,80,80,80] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,8,0,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,27,0,27,0,0,0,27,0,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,29,0,31,0,0,0,0,0,29,0,31], w := [0,0,0,0,0,0,0,0,2048,1024,0,512,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,128,0,128,0,0,0,96,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,64,0,64,0,0,0,0,0,64,0,64] },
    { alpha := 1, par := [0,0,0,0,2,0,0,4,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,20,0,0,0,0,12,31,0,28,0,0,0,0,28,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31], w := [0,0,2048,0,1024,0,0,128,0,0,0,0,512,0,0,0,0,0,0,0,192,0,0,64,0,0,0,0,256,64,0,128,0,0,0,0,128,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,18,18,0,0,0,0,0,0,53,0,29,0,0,18,37,0,34,34,38,0,0,0,0,0,61,22,0,0,0,18,53,50,50,50,0,0,0,61,0,0,53,38,62], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2304,0,1152,0,0,144,480,0,0,0,0,0,0,128,0,64,0,0,576,64,0,288,288,144,0,0,0,0,0,64,64,0,0,0,576,144,288,288,192,0,0,0,64,0,0,144,144,72] },
    { alpha := 1, par := [0,0,0,0,0,2,0,0,0,0,0,0,15,5,0,13,0,0,0,0,0,5,0,21,0,0,0,0,0,13,0,0,0,0,0,0,0,21,0,37,0,0,0,0,0,21,0,45,0,0,53,0,0,21,55,53,0,0,0,61,0,37,0,55], w := [0,0,3584,0,0,1792,0,0,0,0,0,0,64,640,0,320,0,0,0,0,0,896,0,320,0,0,0,0,0,80,0,0,0,0,0,0,0,448,0,200,0,0,0,0,0,448,0,224,0,0,224,0,0,448,64,224,0,0,0,112,0,224,0,112] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,48,0,49,0,0,51,51,48,56,56,57,58,58,58,62], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3072,0,0,0,0,0,0,64,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1536,640,0,320,0,0,160,144,768,384,384,192,192,192,192,96] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,61,0,28,16,0,32,38,34,0,34,36,0,0,0,0,0,61,0,0,0,0,0,0,0,61,62,0,32,56,34,62,58,58,58,39], w := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2048,0,0,0,0,0,0,0,0,0,0,0,128,64,0,64,1024,0,512,64,256,0,256,128,0,0,0,0,0,64,0,0,0,0,0,0,0,64,64,0,384,192,256,64,128,128,128,64] },
    { alpha := 1, par := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,24,24,25,26,26,26,30,0,0,0,0,28,29,30,38,0,0,0,27,60,0,30,0,0,0,0,0,28,0,0,0,0,25,26,27,28,37,30,60], w := [0,0,0,0,0,0,0,0,2816,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1408,648,704,288,352,352,352,176,0,0,0,0,96,176,176,88,0,0,0,144,64,0,104,0,0,0,0,0,112,0,0,0,0,288,128,128,176,64,144,88] }] }

theorem certFPY00_check : certFPY00.check lsqAdj = true := by decide +kernel
theorem certFPY00_bound : certFPY00.bound = 95 := by decide +kernel
/-- Flocco–Pulaj–Yerger's bound at the hard root, kernel-checked: π(L□L, (v1,v1)) ≤ 96. -/
theorem lemke_square_root00 : ∀ c : Nat → Nat, 95 < sumTo 64 c → Solvable lsqAdj 0 c :=
  fun c h => Cert.sound lsqAdj certFPY00 certFPY00_check c (certFPY00_bound ▸ h)
#print axioms lemke_square_root00
end Pebbling
