import PathDiscrepancy.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity.Basic

/-! Larsen [45], Corollary 2, specialized to incidence matrices. The
external premise includes sorted Gram moments. The positive integer rank
is universally quantified before the restriction is chosen. -/
namespace PathDiscrepancy.RMS
open Finset Real
universe u v

def OrderedRanks : Prop :=
  ∀ {V : Type u} {J : Type v} [DecidableEq V] (P : Finset J) (S : Finset V)
    (row : J → Finset V), (∀ i ∈ P, row i ⊆ S) → S.card ≤ P.card →
    0 < traceOne P S row →
    ∃ f : ℕ → ℝ, Antitone f ∧ (∀ i, 0 ≤ f i) ∧
      (∑ i ∈ range S.card, f i = (traceOne P S row : ℝ)) ∧
      (∑ i ∈ range S.card, f i^2 = (traceTwo P S row : ℝ)) ∧
      ∀ k : ℕ, 0 < k → k ≤ min S.card P.card →
        ∃ Y ⊆ S, ∀ c, (k:ℝ)^2 * f (k-1) ≤
          8 * π * (exp 1)^2 * S.card * squares P row Y c

theorem coefficient_bound : 8 * π * (exp 1)^2 ≤ 288 := by
  have e : exp 1 ≤ 3 := by
    apply (Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 2) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have sq := pow_le_pow_left₀ (Real.exp_pos 1).le e 2
  have m := mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four
    (show (0:ℝ) ≤ 8 by norm_num)) sq (sq_nonneg _) (by norm_num)
  exact m.trans (by norm_num)

theorem select_rank {A : Finset ℕ} (ne : A.Nonempty)
    {f : ℕ → ℝ} (anti : Antitone f) :
    ∃ i ∈ A, f i ≤ f (A.card-1) := by
  by_contra h
  have sub : A ⊆ range (A.card-1) := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun le => h ⟨i,hi,anti le⟩)
  have n := card_le_card sub
  rw [card_range] at n
  have p := card_pos.mpr ne
  omega

theorem ordered_larsen (ext : OrderedRanks.{u,v}) : LarsenSpectral.{u,v,_} ℝ := by
  intro V J inst P S row sub wide ht
  obtain ⟨f,anti,_,first,second,hard⟩ := ext P S row sub wide ht
  refine ⟨f,first,second,?_⟩
  intro A inc ne high
  obtain ⟨i,m,le⟩ := select_rank ne anti
  have rank : A.card ≤ S.card := (card_le_card inc).trans_eq (card_range _)
  obtain ⟨Y,inS,lower⟩ := hard A.card (card_pos.mpr ne) (le_min rank (rank.trans wide))
  refine ⟨Y,inS,fun c => ?_⟩
  have h : (traceOne P S row : ℝ) ≤ 4*S.card*f (A.card-1) :=
    (high i m).trans (mul_le_mul_of_nonneg_left le (by positivity))
  have l : (A.card:ℝ)^2 * f (A.card-1) ≤ 288*S.card*squares P row Y c :=
    (lower c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right coefficient_bound (by positivity)) (by positivity))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ (A.card:ℝ)^2 * (4*S.card*f (A.card-1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4*S.card*((A.card:ℝ)^2 * f (A.card-1)) := by ring
    _ ≤ 4*S.card*(288*S.card*squares P row Y c : ℝ) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

end PathDiscrepancy.RMS
