import LemkeSquare.Core
/-!
# Branch-and-bound certificates with partial-strategy cuts

Facts proved here (core Lean 4, kernel `decide` only for instances):
* `reach_mono` / `solvable_mono`: pebbling is monotone; if `q` is solvable and `q ≤ c`
  pointwise, then `c` is solvable. A checked move list for `q` is therefore a cut that
  excludes every configuration `≥ q` at once.
* `Tree.sound`: a checked tree of boxes `lb ≤ C ≤ ub` (splits `C v ≤ k | C v ≥ k+1`,
  `solved` boxes lying above a solvable `q`, empty boxes, and LP leaves with an integer
  dual `(Y, Z, S)` over Weight Function Lemma strategies) bounds `|C| < T` for every
  unsolvable `C` in the root box.
* `caps_sound`: per-vertex caps, each witnessed by a solvable tower `cap v + 1` at `v`.
* `bnb_sound`: caps + tree give `∀ C, T ≤ |C| → Solvable`.
-/
namespace Pebbling

theorem move_mono {c c' : Nat → Nat} (h : ∀ x, c x ≤ c' x) (u v : Nat) (huv : u ≠ v) :
    ∀ x, move c u v x ≤ move c' u v x := by
  intro x
  by_cases hx : x = v
  · rw [hx, move_at_v, move_at_v]; have := h v; omega
  · by_cases hu : x = u
    · rw [hu, move_at_u c huv, move_at_u c' huv]; have := h u; omega
    · rw [move_other c hu hx, move_other c' hu hx]; exact h x

theorem reach_mono {adj : Nat → Nat → Bool} {c d : Nat → Nat} (h : Reach adj c d) :
    ∀ c', (∀ x, c x ≤ c' x) → ∃ d', Reach adj c' d' ∧ ∀ x, d x ≤ d' x := by
  induction h with
  | refl c => intro c' hc; exact ⟨c', Reach.refl _, hc⟩
  | step c d u v hadj h2 huv _ ih =>
    intro c' hc
    obtain ⟨d', hd', hle⟩ := ih (move c' u v) (move_mono hc u v huv)
    exact ⟨d', Reach.step _ _ u v hadj (Nat.le_trans h2 (hc u)) huv hd', hle⟩

theorem solvable_mono {adj : Nat → Nat → Bool} {r : Nat} {c c' : Nat → Nat}
    (h : Solvable adj r c) (hc : ∀ x, c x ≤ c' x) : Solvable adj r c' := by
  obtain ⟨d, hd, hr⟩ := h
  obtain ⟨d', hd', hle⟩ := reach_mono hd c' hc
  exact ⟨d', hd', Nat.le_trans hr (hle r)⟩

/-- Replay a move list; `none` on an illegal move. -/
def run (adj : Nat → Nat → Bool) : (Nat → Nat) → List (Nat × Nat) → Option (Nat → Nat)
  | c, [] => some c
  | c, (u, v) :: ms => if adj u v = true ∧ 2 ≤ c u ∧ u ≠ v then run adj (move c u v) ms else none

theorem run_reach {adj : Nat → Nat → Bool} :
    ∀ (ms : List (Nat × Nat)) (c d : Nat → Nat), run adj c ms = some d → Reach adj c d
  | [], c, d, h => by simp only [run, Option.some.injEq] at h; subst h; exact Reach.refl _
  | (u, v) :: ms, c, d, h => by
    simp only [run] at h
    split at h
    · rename_i hc; exact Reach.step _ _ u v hc.1 hc.2.1 hc.2.2 (run_reach ms _ d h)
    · cases h

/-- Configuration given by a list of (vertex, pebbles). -/
def qf (q : List (Nat × Nat)) : Nat → Nat := fun x => q.foldr (fun p a => if p.1 = x then p.2 + a else a) 0

def solvedBy (adj : Nat → Nat → Bool) (r : Nat) (q ms : List (Nat × Nat)) : Bool :=
  match run adj (qf q) ms with
  | some d => decide (1 ≤ d r)
  | none => false

theorem solvedBy_sound {adj : Nat → Nat → Bool} {r : Nat} {q ms : List (Nat × Nat)}
    (h : solvedBy adj r q ms = true) : Solvable adj r (qf q) := by
  unfold solvedBy at h
  cases hrun : run adj (qf q) ms with
  | none => rw [hrun] at h; cases h
  | some d => rw [hrun] at h; exact ⟨d, run_reach ms _ d hrun, of_decide_eq_true h⟩

theorem qf_out {n x : Nat} (hx : n ≤ x) :
    ∀ q : List (Nat × Nat), q.all (fun p => decide (p.1 < n)) = true → qf q x = 0
  | [], _ => rfl
  | p :: q, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := qf_out hx q h.2
    simp only [qf, List.foldr_cons] at ih ⊢
    have hp : p.1 ≠ x := by omega
    simp only [hp, if_false]; exact ih

/-- A search tree over boxes `lb ≤ C ≤ ub` (coordinates `< n`). -/
inductive Tree
  | leaf (st : List Strat) (z s : List Nat)
  | split (v k : Nat) (l r : Tree)
  | solved (q ms : List (Nat × Nat))
  | empty

def gs (l : List Nat) (v : Nat) : Nat := l.getD v 0

/-- LP leaf: `K·|C| + S·C ≤ (Σ Y_i w_i + Z)·C ≤ Σ Y_i |w_i| + Z·ub < K·T + S·lb`. -/
def leafOk (adj : Nat → Nat → Bool) (n r T K : Nat) (st : List Strat) (z s : List Nat)
    (lb ub : Nat → Nat) : Bool :=
  st.all (Strat.ok adj n r) &&
  (List.range n).all (fun v => decide (K + gs s v ≤ coverAt st v + gs z v)) &&
  decide (boundNum n st + sumTo n (fun v => gs z v * ub v) < K * T + sumTo n (fun v => gs s v * lb v))

def Tree.check (adj : Nat → Nat → Bool) (n r T K : Nat) : Tree → (Nat → Nat) → (Nat → Nat) → Bool
  | .leaf st z s, lb, ub => leafOk adj n r T K st z s lb ub
  | .split v k l rt, lb, ub => decide (v < n) &&
      Tree.check adj n r T K l lb (upd ub v (min (ub v) k)) &&
      Tree.check adj n r T K rt (upd lb v (max (lb v) (k + 1))) ub
  | .solved q ms, lb, _ => solvedBy adj r q ms && q.all (fun p => decide (p.1 < n)) &&
      (List.range n).all (fun x => decide (qf q x ≤ lb x))
  | .empty, lb, ub => (List.range n).any (fun x => decide (ub x < lb x))

theorem leaf_sound {adj : Nat → Nat → Bool} {n r T K : Nat} {st : List Strat} {z s : List Nat}
    {lb ub : Nat → Nat} (h : leafOk adj n r T K st z s lb ub = true) (c : Nat → Nat)
    (hb : ∀ x, x < n → lb x ≤ c x ∧ c x ≤ ub x) (hns : ¬ Solvable adj r c) : sumTo n c < T := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hok, hcov⟩, hbd⟩ := h
  have hA := sumTo_le (f := fun x => (K + gs s x) * c x) (g := fun x => (coverAt st x + gs z x) * c x) n
    (fun x hx => Nat.mul_le_mul_right (c x) (hcov x hx))
  have e1 : (fun x => (K + gs s x) * c x) = (fun x => K * c x + gs s x * c x) :=
    funext fun x => Nat.add_mul _ _ _
  have e2 : (fun x => (coverAt st x + gs z x) * c x) = (fun x => coverAt st x * c x + gs z x * c x) :=
    funext fun x => Nat.add_mul _ _ _
  rw [e1, e2, sumTo_add, sumTo_add, sumTo_mul, sum_strats] at hA
  have hB := sum_le_bound (n := n) c hns st (List.all_eq_true.mpr hok)
  have hZ : sumTo n (fun x => gs z x * c x) ≤ sumTo n (fun x => gs z x * ub x) :=
    sumTo_le n (fun x hx => Nat.mul_le_mul_left _ (hb x hx).2)
  have hS : sumTo n (fun x => gs s x * lb x) ≤ sumTo n (fun x => gs s x * c x) :=
    sumTo_le n (fun x hx => Nat.mul_le_mul_left _ (hb x hx).1)
  have hK : K * sumTo n c < K * T := by omega
  exact Nat.lt_of_mul_lt_mul_left hK

theorem Tree.sound (adj : Nat → Nat → Bool) (n r T K : Nat) :
    ∀ (t : Tree) (lb ub : Nat → Nat), t.check adj n r T K lb ub = true →
      ∀ c, (∀ x, x < n → lb x ≤ c x ∧ c x ≤ ub x) → ¬ Solvable adj r c → sumTo n c < T
  | .leaf st z s, lb, ub, h, c, hb, hns => leaf_sound h c hb hns
  | .split v k l rt, lb, ub, h, c, hb, hns => by
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hl⟩, hr⟩ := h
    by_cases hc : c v ≤ k
    · refine Tree.sound adj n r T K l lb _ hl c (fun x hx => ?_) hns
      have hbx := hb x hx
      by_cases e : x = v
      · subst e; simp only [upd, if_pos]; omega
      · simp only [upd, e, if_false]; exact hbx
    · refine Tree.sound adj n r T K rt _ ub hr c (fun x hx => ?_) hns
      have hbx := hb x hx
      by_cases e : x = v
      · subst e; simp only [upd, if_pos]; omega
      · simp only [upd, e, if_false]; exact hbx
  | .solved q ms, lb, ub, h, c, hb, hns => by
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exfalso; apply hns
    refine solvable_mono (solvedBy_sound h1) (fun x => ?_)
    by_cases hx : x < n
    · exact Nat.le_trans (h3 x hx) (hb x hx).1
    · rw [qf_out (n := n) (x := x) (by omega) q (List.all_eq_true.mpr (fun p hp => decide_eq_true (h2 p hp)))]; exact Nat.zero_le _
  | .empty, lb, ub, h, c, hb, _ => by
    simp only [Tree.check, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨x, hx, hlt⟩ := h
    have := hb x hx; omega

/-- Caps: `cap r = 0`, and for every other vertex a tower of `cap v + 1` is solvable. -/
def capsOk (adj : Nat → Nat → Bool) (n r : Nat) (cap : List Nat) (towers : List (List (Nat × Nat))) : Bool :=
  (List.range n).all (fun v => (v == r && gs cap v == 0) || solvedBy adj r [(v, gs cap v + 1)] (towers.getD v []))

theorem caps_sound {adj : Nat → Nat → Bool} {n r : Nat} {cap : List Nat} {towers : List (List (Nat × Nat))}
    (h : capsOk adj n r cap towers = true) (c : Nat → Nat) (hns : ¬ Solvable adj r c) :
    ∀ x, x < n → 0 ≤ c x ∧ c x ≤ gs cap x := by
  intro x hx
  simp only [capsOk, List.all_eq_true, List.mem_range] at h
  have hx' := h x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx'
  refine ⟨Nat.zero_le _, Classical.byContradiction fun hlt => hns ?_⟩
  rcases hx' with ⟨e, e0⟩ | hs
  · subst e; exact ⟨c, Reach.refl _, by omega⟩
  · refine solvable_mono (solvedBy_sound hs) (fun y => ?_)
    simp only [qf, List.foldr_cons, List.foldr_nil]
    by_cases e : x = y
    · subst e; simp only [if_pos]; omega
    · simp only [e, if_false]; exact Nat.zero_le _

theorem bnb_sound (adj : Nat → Nat → Bool) (n r T K : Nat) (cap : List Nat)
    (towers : List (List (Nat × Nat))) (t : Tree)
    (hc : capsOk adj n r cap towers = true) (ht : t.check adj n r T K (fun _ => 0) (gs cap) = true) :
    ∀ c : Nat → Nat, T ≤ sumTo n c → Solvable adj r c := by
  intro c hT
  apply Classical.byContradiction; intro hns
  have := Tree.sound adj n r T K t _ _ ht c (fun x hx => caps_sound hc c hns x hx) hns
  omega

end Pebbling
