import UniqueShortestPaths.Completion
import UniqueShortestPaths.Flow

/-! The separate proof obligations for Lemmas 3.7 and 3.9. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Path V}

theorem represent_piece (P : I → Path V) (i : I) {b : ℝ} {p : Path V}
    (hp : Piece (P i).source (P i).target b p) :
    ∃ y : Rows P → ℝ, (∀ j, 0 ≤ y j) ∧
      ∑ j, y j • matrix P j = p.flow - b • (P i).flow := by
  have single (r : Rows P) : ∃ y : Rows P → ℝ, (∀ j, 0 ≤ y j) ∧
      ∑ j, y j • matrix P j = matrix P r := by
    refine ⟨fun j => if r = j then 1 else 0,fun j => ?_,?_⟩
    · dsimp; split <;> simp
    · simp [ite_smul]
  rcases hp with ⟨rfl,hs,ht,hp⟩ | ⟨rfl,hc⟩
  · by_cases he : p = P i
    · exact ⟨0,by simp [he]⟩
    · simpa [matrix] using single (.inl ⟨(i,p),hs,ht,hp,he⟩)
  · simpa [matrix] using single (.inr ⟨p,hc⟩)

theorem represent_difference (P : I → Path V) (i : I) {r : ℝ} {f : Vector V}
    (hd : Decomp (P i).source (P i).target r f) :
    ∃ y : Rows P → ℝ, (∀ j, 0 ≤ y j) ∧
      ∑ j, y j • matrix P j = f - r • (P i).flow := by
  induction hd with
  | nil => exact ⟨0,by simp⟩
  | @add r b a f p ha hp _ ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,hz'⟩ := represent_piece P i hp
    refine ⟨fun j => y j + a * z j, fun j => add_nonneg (hy j) (mul_nonneg ha.le (hz j)),?_⟩
    simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum,he,hz']
    module

/-- Lemma 3.9. Group path and cycle terms by row. -/
theorem not_rigid_certificate (h : ¬ Rigid (multiflow P)) : Certificate (matrix P) := by
  unfold Rigid at h
  push Not at h
  obtain ⟨G,hG,hne⟩ := h
  have rep (i : I) : ∃ y : Rows P → ℝ, (∀ j, 0 ≤ y j) ∧
      ∑ j, y j • matrix P j = G i - multiflow P i := by
    have hf : IsFlow (P i).source (P i).target 1 (G i) :=
      ⟨zero_le_one,hG.1 i,by rw [hG.2.1 i]; simp [multiflow]⟩
    simpa [multiflow] using represent_difference P i (decompose hf)
  choose y hy he using rep
  refine ⟨fun j => ∑ i, y i j, ?_, fun j => sum_nonneg (fun i _ => hy i j), ?_⟩
  · intro hz
    apply hne
    funext i
    have hzi (j : Rows P) : y i j = 0 := by
      have h0 : ∑ k, y k j = 0 := congrFun hz j
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => hy k j)).mp h0 i (mem_univ _)
    have hi := he i
    simp only [hzi,zero_smul,sum_const_zero] at hi
    exact sub_eq_zero.mp hi.symm
  · simp only [sum_smul]
    rw [sum_comm]
    simp only [he,sum_sub_distrib,hG.2.2,sub_self]

/-- Lemma 3.7 in the setting of Theorem 3.5. -/
theorem strong_iff_feasible (hs : ∀ i, (P i).Simple) :
    Strong P ↔ StrictlyFeasible (matrix P) := by
  exact ⟨complete_graph, feasible_strong hs⟩

/-- The paper's chain of equivalences through all four intermediate results. -/
theorem via_alternative (P : I → Path V) (hs : ∀ i, (P i).Simple)
    (hk : 2 ≤ Fintype.card I) : Strong P ↔ Rigid (multiflow P) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  rw [strong_iff_feasible hs,gordan]
  exact ⟨fun hn => Classical.byContradiction (fun h => hn (not_rigid_certificate h)),
    fun hr hc => certificate_not_rigid i hs hc hr⟩

end UniqueShortestPaths
