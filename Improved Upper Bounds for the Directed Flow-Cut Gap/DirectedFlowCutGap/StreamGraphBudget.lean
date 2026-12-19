import DirectedFlowCutGap.StreamResidualLaw

/-! Separate the recorded charge for factor search from all later work.
This concerns the charge returned by the graph solver. It does not assume
that charge already bounds bit time on a physical machine. -/
namespace DirectedFlowCutGap.StreamGraphBudget

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut)
open StreamResidualWire (SamplerCost draw drawCuts sample)
open StoredResidualFrames (build build_spec)
open StoredFamilyPolynomial (size)
open StoredResidualCost (extra extra_eval limit_mono)
open ForwardFactorScan (solve)
open Polynomial

theorem sample_bound {p : Polynomial ℕ} (cover : SamplerCost p)
    (xs : List Bits) (tape : Bits) : (sample tape xs).2 ≤ p.eval (size xs) := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs => exact cover (x::xs) (Nat.zero_lt_succ xs.length) tape

theorem cuts_bound {p : Polynomial ℕ} (cover : SamplerCost p)
    {n : ℕ} (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) :
    (drawCuts paid xs tape).2 ≤ StoredResidualWire.limit p n xs.length := by
  obtain ⟨eq,work,len⟩ := build_spec paid xs
  have price := (sample_bound cover (build paid xs).1 tape).trans
    (PhysicalIntegerRoundingCost.eval_mono p ((congrArg size eq).le.trans len))
  simp only [drawCuts,StoredResidualWire.limit]
  omega

/-- The solver pays for search exactly once, even on short tapes, invalid
inputs or a failed search. All subsequent work has one tape-independent
polynomial bound in the graph encoding length. -/
theorem draw_charge : ∃ q : Polynomial ℕ, ∀ source tape,
    (solve source).2 + 1 ≤ (draw source tape).2 ∧
    (draw source tape).2 ≤ (solve source).2 + q.eval source.length := by
  obtain ⟨p,cover⟩ := StreamFamilyPolynomial.polynomial
  refine ⟨extra p + 1,fun source tape => ?_⟩
  rw [eval_add,eval_one]
  simp only [draw]
  cases found : (solve source).1 with
  | none => exact ⟨le_rfl,by dsimp only; omega⟩
  | some result =>
    obtain ⟨n,a,paid,xs⟩ := result
    obtain ⟨dim,rows⟩ := StoredResidualLength.bounds found
    have price := ((cuts_bound cover paid xs tape).trans
      (limit_mono p dim rows)).trans_eq (extra_eval p source.length).symm
    dsimp only
    omega

/-- For any input class the only remaining polynomial recorded-charge
obligation for the whole sampler is the graph search on that class. -/
theorem polynomial_iff (P : Bits → Prop) :
    (∃ q : Polynomial ℕ, ∀ source, P source → ∀ tape,
      (draw source tape).2 ≤ q.eval source.length) ↔
    (∃ p : Polynomial ℕ, ∀ source, P source →
      (solve source).2 ≤ p.eval source.length) := by
  obtain ⟨q,bound⟩ := draw_charge
  constructor
  · rintro ⟨p,price⟩
    exact ⟨p,fun s h => (Nat.le_succ _).trans ((bound s []).1.trans (price s h []))⟩
  · rintro ⟨p,price⟩
    refine ⟨p+q,fun s h t => ?_⟩
    rw [eval_add]
    exact (bound s t).2.trans (Nat.add_le_add_right (price s h) _)

end DirectedFlowCutGap.StreamGraphBudget
