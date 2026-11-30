import LemkeSquare.BnB
/-!
# Branch-and-bound certificates, scalable form

Same logic as `BnB.lean`, but the weight-function rows are validated once (`rowsOk`) and each
LP leaf refers to them by index with a multiplier, building its coverage vector in linear time.
-/
namespace Pebbling

structure Row where
  par : List Nat
  w : List Nat
  sum : Nat

def Row.toStrat (x : Row) : Strat := { alpha := 1, par := x.par, w := x.w }

def rowOk (adj : Nat → Nat → Bool) (n r : Nat) (x : Row) : Bool :=
  x.toStrat.ok adj n r && (x.sum == sumTo n x.toStrat.wf)

def rowsOk (adj : Nat → Nat → Bool) (n r : Nat) (rows : List Row) : Bool := rows.all (rowOk adj n r)

def rowAt : List Row → Nat → Row
  | [], _ => ⟨[], [], 0⟩
  | x :: _, 0 => x
  | _ :: xs, k + 1 => rowAt xs k

theorem rowAt_ok {adj : Nat → Nat → Bool} {n r : Nat} :
    ∀ (rows : List Row) (i : Nat), rowsOk adj n r rows = true → rowOk adj n r (rowAt rows i) = true
  | [], _, _ => by
    have hz : sumTo n (Row.toStrat ⟨[], [], 0⟩).wf = 0 := by
      have : ∀ k, sumTo k (Row.toStrat ⟨[], [], 0⟩).wf = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp only [sumTo, ih]; rfl
      exact this n
    simp only [Row.toStrat] at hz
    simp [rowAt, rowOk, Strat.ok, Row.toStrat, Strat.wf]
    exact hz.symm
  | x :: xs, 0, h => by
    simp only [rowsOk, List.all_cons, Bool.and_eq_true] at h; exact h.1
  | x :: xs, k + 1, h => by
    simp only [rowsOk, List.all_cons, Bool.and_eq_true] at h
    exact rowAt_ok xs k (by simp only [rowsOk]; exact h.2)

/-- `acc + y * w`, pointwise. -/
def addScaled : List Nat → Nat → List Nat → List Nat
  | a :: as, y, b :: bs => (a + y * b) :: addScaled as y bs
  | as, _, [] => as
  | [], y, b :: bs => (y * b) :: addScaled [] y bs

theorem gs_addScaled : ∀ (as : List Nat) (y : Nat) (bs : List Nat) (v : Nat),
    gs (addScaled as y bs) v = gs as v + y * gs bs v
  | a :: as, y, b :: bs, 0 => by simp [addScaled, gs]
  | a :: as, y, b :: bs, v + 1 => by
    have := gs_addScaled as y bs v; simp only [gs, List.getD_cons_succ] at this ⊢; simp only [addScaled, List.getD_cons_succ]; exact this
  | as, y, [], v => by simp [addScaled, gs]
  | [], y, b :: bs, 0 => by simp [addScaled, gs]
  | [], y, b :: bs, v + 1 => by
    have := gs_addScaled [] y bs v; simp only [gs, List.getD_cons_succ] at this ⊢; simp only [addScaled, List.getD_cons_succ]; exact this

def cov (rows : List Row) (ys : List (Nat × Nat)) : List Nat :=
  ys.foldr (fun p acc => addScaled acc p.2 (rowAt rows p.1).w) []

def bnum (rows : List Row) (ys : List (Nat × Nat)) : Nat :=
  ys.foldr (fun p a => a + p.2 * (rowAt rows p.1).sum) 0

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumTo, ih]

theorem cov_le {adj : Nat → Nat → Bool} {n r : Nat} {rows : List Row} (hr : rowsOk adj n r rows = true)
    (c : Nat → Nat) (hns : ¬ Solvable adj r c) :
    ∀ ys : List (Nat × Nat), sumTo n (fun v => gs (cov rows ys) v * c v) ≤ bnum rows ys
  | [] => by
    have : (fun v => gs (cov rows []) v * c v) = fun _ => 0 := by
      funext v; simp [cov, gs]
    rw [this, sumTo_zero]; exact Nat.zero_le _
  | p :: ps => by
    have ih := cov_le hr c hns ps
    have hok := rowAt_ok rows p.1 hr
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq] at hok
    have hw := strat_ineq hok.1 c hns
    have e : (fun v => gs (cov rows (p :: ps)) v * c v) =
        fun v => gs (cov rows ps) v * c v + p.2 * ((rowAt rows p.1).toStrat.wf v * c v) := by
      funext v
      simp only [cov, List.foldr_cons]
      rw [gs_addScaled]
      simp only [Row.toStrat, Strat.wf, gs]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, sumTo_add, sumTo_mul]
    simp only [bnum, List.foldr_cons]
    have : (rowAt rows p.1).sum = sumTo n (rowAt rows p.1).toStrat.wf := hok.2
    simp only [bnum] at ih
    rw [this]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ hw)

def leafOk2 (n T K : Nat) (rows : List Row) (ys : List (Nat × Nat)) (z s : List Nat)
    (lb ub : Nat → Nat) : Bool :=
  let cv := cov rows ys
  (List.range n).all (fun v => decide (K + gs s v ≤ gs cv v + gs z v)) &&
  decide (bnum rows ys + sumTo n (fun v => gs z v * ub v) < K * T + sumTo n (fun v => gs s v * lb v))

theorem leaf2_sound {adj : Nat → Nat → Bool} {n r T K : Nat} {rows : List Row} (hr : rowsOk adj n r rows = true)
    {ys : List (Nat × Nat)} {z s : List Nat} {lb ub : Nat → Nat} (h : leafOk2 n T K rows ys z s lb ub = true)
    (c : Nat → Nat) (hb : ∀ x, x < n → lb x ≤ c x ∧ c x ≤ ub x) (hns : ¬ Solvable adj r c) : sumTo n c < T := by
  simp only [leafOk2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hcov, hbd⟩ := h
  have hA := sumTo_le (f := fun x => (K + gs s x) * c x) (g := fun x => (gs (cov rows ys) x + gs z x) * c x) n
    (fun x hx => Nat.mul_le_mul_right (c x) (hcov x hx))
  have e1 : (fun x => (K + gs s x) * c x) = (fun x => K * c x + gs s x * c x) :=
    funext fun x => Nat.add_mul _ _ _
  have e2 : (fun x => (gs (cov rows ys) x + gs z x) * c x) = (fun x => gs (cov rows ys) x * c x + gs z x * c x) :=
    funext fun x => Nat.add_mul _ _ _
  rw [e1, e2, sumTo_add, sumTo_add, sumTo_mul] at hA
  have hB := cov_le hr c hns ys
  have hZ : sumTo n (fun x => gs z x * c x) ≤ sumTo n (fun x => gs z x * ub x) :=
    sumTo_le n (fun x hx => Nat.mul_le_mul_left _ (hb x hx).2)
  have hS : sumTo n (fun x => gs s x * lb x) ≤ sumTo n (fun x => gs s x * c x) :=
    sumTo_le n (fun x hx => Nat.mul_le_mul_left _ (hb x hx).1)
  have hK : K * sumTo n c < K * T := by omega
  exact Nat.lt_of_mul_lt_mul_left hK

inductive Tree2
  | leaf (ys : List (Nat × Nat)) (z s : List Nat)
  | split (v k : Nat) (l r : Tree2)
  | solved (q ms : List (Nat × Nat))
  | empty

def Tree2.check (adj : Nat → Nat → Bool) (n r T K : Nat) (rows : List Row) :
    Tree2 → (Nat → Nat) → (Nat → Nat) → Bool
  | .leaf ys z s, lb, ub => leafOk2 n T K rows ys z s lb ub
  | .split v k l rt, lb, ub => decide (v < n) &&
      Tree2.check adj n r T K rows l lb (upd ub v (min (ub v) k)) &&
      Tree2.check adj n r T K rows rt (upd lb v (max (lb v) (k + 1))) ub
  | .solved q ms, lb, _ => solvedBy adj r q ms && q.all (fun p => decide (p.1 < n)) &&
      (List.range n).all (fun x => decide (qf q x ≤ lb x))
  | .empty, lb, ub => (List.range n).any (fun x => decide (ub x < lb x))

theorem Tree2.sound (adj : Nat → Nat → Bool) (n r T K : Nat) (rows : List Row) (hr : rowsOk adj n r rows = true) :
    ∀ (t : Tree2) (lb ub : Nat → Nat), t.check adj n r T K rows lb ub = true →
      ∀ c, (∀ x, x < n → lb x ≤ c x ∧ c x ≤ ub x) → ¬ Solvable adj r c → sumTo n c < T
  | .leaf ys z s, lb, ub, h, c, hb, hns => leaf2_sound hr h c hb hns
  | .split v k l rt, lb, ub, h, c, hb, hns => by
    simp only [Tree2.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hl⟩, hrt⟩ := h
    by_cases hc : c v ≤ k
    · refine Tree2.sound adj n r T K rows hr l lb _ hl c (fun x hx => ?_) hns
      have hbx := hb x hx
      by_cases e : x = v
      · subst e; simp only [upd, if_pos]; omega
      · simp only [upd, e, if_false]; exact hbx
    · refine Tree2.sound adj n r T K rows hr rt _ ub hrt c (fun x hx => ?_) hns
      have hbx := hb x hx
      by_cases e : x = v
      · subst e; simp only [upd, if_pos]; omega
      · simp only [upd, e, if_false]; exact hbx
  | .solved q ms, lb, ub, h, c, hb, hns => by
    simp only [Tree2.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exfalso; apply hns
    refine solvable_mono (solvedBy_sound h1) (fun x => ?_)
    by_cases hx : x < n
    · exact Nat.le_trans (h3 x hx) (hb x hx).1
    · rw [qf_out (n := n) (x := x) (by omega) q (List.all_eq_true.mpr (fun p hp => decide_eq_true (h2 p hp)))]
      exact Nat.zero_le _
  | .empty, lb, ub, h, c, hb, _ => by
    simp only [Tree2.check, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨x, hx, hlt⟩ := h
    have := hb x hx; omega

theorem bnb2_sound (adj : Nat → Nat → Bool) (n r T K : Nat) (cap : List Nat)
    (towers : List (List (Nat × Nat))) (rows : List Row) (t : Tree2)
    (hc : capsOk adj n r cap towers = true) (hr : rowsOk adj n r rows = true)
    (ht : t.check adj n r T K rows (fun _ => 0) (gs cap) = true) :
    ∀ c : Nat → Nat, T ≤ sumTo n c → Solvable adj r c := by
  intro c hT
  apply Classical.byContradiction; intro hns
  have := Tree2.sound adj n r T K rows hr t _ _ ht c (fun x hx => caps_sound hc c hns x hx) hns
  omega

/-! ## Chunked certificates: boxes as explicit lists, subtrees checked in separate modules -/

def Good (adj : Nat → Nat → Bool) (n r T : Nat) (lb ub : Nat → Nat) : Prop :=
  ∀ c, (∀ x, x < n → lb x ≤ c x ∧ c x ≤ ub x) → ¬ Solvable adj r c → sumTo n c < T

theorem Tree2.good (adj : Nat → Nat → Bool) (n r T K : Nat) (rows : List Row) (hr : rowsOk adj n r rows = true)
    (t : Tree2) (lb ub : Nat → Nat) (h : t.check adj n r T K rows lb ub = true) : Good adj n r T lb ub :=
  Tree2.sound adj n r T K rows hr t lb ub h

def splitOk (n v k : Nat) (lb ub lbR ubL : List Nat) : Bool :=
  decide (v < n) && (List.range n).all (fun x =>
    (gs ubL x == (if x = v then min (gs ub v) k else gs ub x)) &&
    (gs lbR x == (if x = v then max (gs lb v) (k + 1) else gs lb x)))

theorem split_good {adj : Nat → Nat → Bool} {n r T v k : Nat} {lb ub lbR ubL : List Nat}
    (h : splitOk n v k lb ub lbR ubL = true)
    (hl : Good adj n r T (gs lb) (gs ubL)) (hrt : Good adj n r T (gs lbR) (gs ub)) :
    Good adj n r T (gs lb) (gs ub) := by
  intro c hb hns
  simp only [splitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hv, hall⟩ := h
  by_cases hc : c v ≤ k
  · refine hl c (fun x hx => ?_) hns
    have hbx := hb x hx; have ⟨e1, _⟩ := hall x hx
    rw [e1]; by_cases e : x = v
    · subst e; simp only [if_pos]; omega
    · simp only [e, if_false]; exact hbx
  · refine hrt c (fun x hx => ?_) hns
    have hbx := hb x hx; have ⟨_, e2⟩ := hall x hx
    rw [e2]; by_cases e : x = v
    · subst e; simp only [if_pos]; omega
    · simp only [e, if_false]; exact hbx

theorem good_final {adj : Nat → Nat → Bool} {n r T : Nat} {cap : List Nat} {towers : List (List (Nat × Nat))}
    (hc : capsOk adj n r cap towers = true) (hz : (List.range n).all (fun x => gs (List.replicate n 0) x == 0) = true)
    (hg : Good adj n r T (gs (List.replicate n 0)) (gs cap)) :
    ∀ c : Nat → Nat, T ≤ sumTo n c → Solvable adj r c := by
  intro c hT
  apply Classical.byContradiction; intro hns
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hz
  have := hg c (fun x hx => ⟨by rw [hz x hx]; exact Nat.zero_le _, (caps_sound hc c hns x hx).2⟩) hns
  omega

end Pebbling
