import Restoration.Consequences

namespace Restoration
open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E} {p : Path G}
variable {F : Finset E} {δ : ℝ} {f k skip : ℕ}

/-- Count each adjacency once. Its left interval is post-light or its right
interval is pre-light. The two orientations have separate capacity bounds. -/
theorem Rows.adjacencies (B : Rows p δ) (h : p.Valid F 0 p.n)
    (lb : ∀ e, δ ≤ G.w e) (r : ℕ)
    (pay : ∀ s i, i < B.m → B.Light s i → r < (B.charges s F i).card) :
    (B.m-1)*(r+1) ≤ 8 * F.card := by
  let a i := (B.charges .right F i).card
  let b i := (B.charges .left F i).card
  have localBound : ∀ i ∈ range (B.m-1), r+1 ≤ a i + b (i+1) := by
    intro i hi
    have hi' := mem_range.mp hi
    rcases le_total (B.size i) (B.size (i+1)) with lt | gt
    · exact Nat.le_add_right_of_le (pay .right i (by omega) ⟨by omega, lt⟩)
    · exact Nat.le_add_left_of_le (pay .left (i+1) (by omega) ⟨Nat.succ_pos _, gt⟩)
  have total := sum_le_sum localBound
  rw [sum_const, smul_eq_mul, card_range, sum_add_distrib] at total
  have hr : ∑ i ∈ range B.m, a i ≤ 4 * F.card := B.corollary22 .right h lb
  have hl : ∑ i ∈ range B.m, b i ≤ 4 * F.card := B.corollary22 .left h lb
  by_cases hn : B.m = 0
  · simp [hn]
  have eq : B.m = B.m-1+1 := by omega
  conv at hr => lhs; arg 1; rw [eq]
  conv at hl => lhs; arg 1; rw [eq]
  rw [sum_range_succ] at hr
  rw [sum_range_succ'] at hl
  omega

theorem strict_count {m : ℕ} (hk : 0 < k)
    (cap : (m-1)*(f/k+1) ≤ 8*f) : m ≤ 8*k := by
  by_contra! bad
  have a := Nat.mul_le_mul_right (f/k+1) (show 8*k ≤ m-1 by omega)
  rw [Nat.mul_assoc] at a
  have b : f < k * (f/k+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  omega

theorem Greedy.size_bound (g : Greedy (p.Replacement (f/k)) p.n skip 0)
    (v : p.Valid F 0 p.n) (small : F.card ≤ f) (hk : 0 < k)
    (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G) : g.m ≤ 8*k :=
  strict_count hk (((intervals p g hs unit).adjacencies v (skip_lb unit) (f/k)
    (fun s _ hi => g.exact_charge v hs unit s hi)).trans (Nat.mul_le_mul_left _ small))

theorem theorem4_upper (unit : UnitWeights G) (hk : 0 < k) (_ : k ≤ f)
    (v : p.Replacement f 0 p.n) :
    ∃ q, q ≤ 8*k+1 ∧ p.Partition q (f/k) 0 p.n := by
  obtain ⟨F, small, valid⟩ := v
  obtain ⟨g⟩ := Greedy.exact_exists valid (f/k) (Nat.zero_le 1) (fun _ => unit)
  exact ⟨_, Nat.succ_le_succ (g.size_bound valid small hk (Nat.zero_le 1) (fun _ => unit)),
    g.partition⟩

theorem theorem6 (hk : 0 < k) (_ : k ≤ f) (v : p.Replacement f 0 p.n) :
    ∃ m, m ≤ 8*k ∧ Nonempty (Alternating p m (f/k)) := by
  obtain ⟨F, small, valid⟩ := v
  have u : 1 = (0 : ℕ) → UnitWeights G := fun e => (Nat.one_ne_zero e).elim
  obtain ⟨g⟩ := Greedy.exact_exists valid (f/k) (le_refl 1) u
  exact ⟨_, g.size_bound valid small hk le_rfl u, ⟨g.alternating⟩⟩

end Restoration
