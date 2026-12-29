import UniqueShortestPaths.Flow

/-! The complete-graph step in Lemma 3.7. A single large penalty on every
unused arc suffices because the comparison matrix has finitely many rows. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Path V}

def penalty (E : Set (Arc V)) (e : Arc V) : ℝ := if e ∈ E then 0 else 1

theorem penalty_zero {p : Path V} {E : Set (Arc V)} (h : p.Walk E) :
    p.flow ⬝ᵥ penalty E = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases he : e ∈ E
  · simp [penalty,he]
  have hz : p.flow e = 0 := le_antisymm (le_of_not_gt (fun hp => he (h.2 e hp))) (p.nonneg e)
  simp [hz]

theorem penalty_pos {p : Path V} {E : Set (Arc V)} (hp : p.Proper) (h : ¬ p.Walk E) :
    0 < p.flow ⬝ᵥ penalty E := by
  have hn : ¬ ∀ e, 0 < p.flow e → e ∈ E := fun hh => h ⟨hp,hh⟩
  push Not at hn
  obtain ⟨e,he,he'⟩ := hn
  refine sum_pos' (fun d _ => mul_nonneg (p.nonneg d) ?_) ⟨e,mem_univ _,?_⟩
  · unfold penalty
    split <;> simp
  · simpa [penalty,he'] using he

theorem complete_graph (h : Strong P) : StrictlyFeasible (matrix P) := by
  obtain ⟨E,w,hw,hc⟩ := positive_witness h
  let z := penalty E
  have row (j : Rows P) : (matrix P j ⬝ᵥ z = 0 ∧ 0 < matrix P j ⬝ᵥ w) ∨
      0 < matrix P j ⬝ᵥ z := by
    rcases j with x|c
    · obtain ⟨hs,ht,hp,hn⟩ := x.property
      simp only [matrix,sub_dotProduct,z,penalty_zero (hw x.val.1).1,sub_zero]
      by_cases hx : x.val.2.Walk E
      · left
        refine ⟨penalty_zero hx,?_⟩
        simpa [Path.cost_flow] using (hw x.val.1).2 x.val.2 hx hs ht hn
      exact .inr (penalty_pos (Path.simple_proper hp) hx)
    · obtain ⟨c,a,q,rfl,hne,ht,hq⟩ := c
      have hv : (Path.step a q).Proper := ⟨hne,Path.simple_proper hq⟩
      by_cases hx : (Path.step a q).Walk E
      · left
        refine ⟨penalty_zero hx,?_⟩
        have hl : 1 < (Path.step a q).nodes.length := by cases q <;> simp [Path.nodes]
        simpa only [matrix,Path.cost_flow] using hc _ hx ht hl
      exact .inr (penalty_pos hv hx)
  let cutoff := fun j => -(matrix P j ⬝ᵥ w) / (matrix P j ⬝ᵥ z)
  obtain ⟨M,hM⟩ := (Set.finite_range cutoff).bddAbove
  refine ⟨w + (M + 1) • z,fun j => ?_⟩
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  rcases row j with ⟨hz,hp⟩ | hp
  · simpa [hz] using hp
  have hu : cutoff j < M + 1 :=
    lt_of_le_of_lt (hM (Set.mem_range_self j)) (by linarith)
  linarith only [(div_lt_iff₀ hp).mp hu]

end UniqueShortestPaths
