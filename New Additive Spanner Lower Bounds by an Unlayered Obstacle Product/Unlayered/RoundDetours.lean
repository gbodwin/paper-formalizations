import Unlayered.Exclusive
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid SimpleGraph Product
open scoped Classical
noncomputable section

variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)
  (a : (R.config hn).Demand)
  (p : (R.config hn).product.Walk ((R.config hn).pair a).1 ((R.config hn).pair a).2)

theorem gap_scale : R.T^2 = 1400000000000^2*P.c^130*R.d := by
  unfold T d;ring

theorem positive : 0 < (R.config hn).m := by
  have := R.connector_length hn
  have := P.mp
  omega

theorem off (h : ∃ b i e, e ∈ p.edges ∧ e ∈ (R.config hn).chain b i ∧
    e ∉ ((R.config hn).path a).edges) : ¬ (R.config hn).Covered a p.edges := by
  obtain ⟨b,i,e,he,hb,ha⟩ := h
  apply (R.config hn).off_route a (R.positive hn) he hb
  rw [← ((R.config hn).path_spec a).2]
  simpa using ha

/-- The expensive case, on the actual graph. -/
theorem lemma17 (h : (R.config hn).Pieces a p true) :
    2*((R.config hn).path a).length + R.d ≤ 2*p.length := by
  rw [((R.config hn).path_spec a).1]
  exact (R.costs hn a).lemma17 p h

/-- An extra connector is unavoidable even if all moves are inexpensive. -/
theorem lemma18 (h : (R.config hn).Pieces a p false)
    (he : ∃ b i e, e ∈ p.edges ∧ e ∈ (R.config hn).chain b i ∧ e ∉ ((R.config hn).path a).edges) :
    ((R.config hn).path a).length + 4*P.m ≤ p.length := by
  rw [((R.config hn).path_spec a).1,← R.connector_length hn]
  exact (R.costs hn a).lemma18 p h (R.off hn a p he)

/-- A single connector edge outside the reference path suffices. -/
theorem lemma19 (hp : p.IsPath)
    (he : ∃ b i e, e ∈ p.edges ∧ e ∈ (R.config hn).chain b i ∧ e ∉ ((R.config hn).path a).edges) :
    2*((R.config hn).path a).length + R.d ≤ 2*p.length := by
  apply (R.costs hn a).lemma19 p hp _ (R.off hn a p he)
  rw [R.connector_length hn]
  exact_mod_cast (show (R.d : ℝ) ≤ 4*P.m by linarith [R.small,Nat.cast_nonneg (α := ℝ) R.d])
end
end Unlayered.Round.Setup
