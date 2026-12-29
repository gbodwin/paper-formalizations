import UniqueShortestPaths.Certificates

/-! The weighted definition and the complete scope of the matrix test in §3. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {V I : Type*} (P : I → Path V)

/-- Definition 3.4, with a separate weight on each path occurrence. -/
def weightedMultiflow (w : I → ℝ) (i : I) : Vector V := w i • (P i).flow

theorem weightedMultiflow_formula (w : I → ℝ) (i : I) :
    weightedMultiflow P w i =
      w i • ((P i).boundary + edge (P i).source (P i).target) := by
  simp [weightedMultiflow, Path.boundary]

theorem weightedMultiflow_unit : weightedMultiflow P (fun _ => 1) = multiflow P := by
  funext i
  simp [weightedMultiflow, multiflow]

variable [Fintype V]

theorem weightedMultiflow_isFlow (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I) :
    IsFlow (P i).source (P i).target (w i) (weightedMultiflow P w i) :=
  ⟨hw i, fun e => mul_nonneg (hw i) ((P i).nonneg e), by simp [weightedMultiflow]⟩

/-- For a nonsimple prescription every simple piece competes strictly.
Thus every nonempty decomposition has strictly greater cost than the
same demand on the prescription, including the decomposition of that
prescription itself. -/
private theorem strict_pieces (i : I) (hn : ¬ (P i).Simple) {w : Vector V}
    (hw : ∀ j, 0 < matrix P j ⬝ᵥ w) {r : ℝ} {f : Vector V}
    (d : Decomp (P i).source (P i).target r f) :
    (r = 0 ∧ f = 0) ∨ r * ((P i).flow ⬝ᵥ w) < f ⬝ᵥ w := by
  induction d with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @add r b a f p ha hp _ ih =>
    have h : b * ((P i).flow ⬝ᵥ w) < p.flow ⬝ᵥ w := by
      rcases hp with ⟨rfl,hs,ht,hp⟩ | ⟨rfl,hc⟩
      · have he : p ≠ P i := fun e => hn (e ▸ hp)
        simpa [matrix, sub_dotProduct] using hw (.inl ⟨(i,p),hs,ht,hp,he⟩)
      · simpa [matrix] using hw (.inr ⟨p,hc⟩)
    have hl : r * ((P i).flow ⬝ᵥ w) ≤ f ⬝ᵥ w := by
      rcases ih with ⟨rfl,rfl⟩ | h'
      · simp
      · exact h'.le
    right
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_mul, mul_assoc]
    exact add_lt_add_of_le_of_lt hl (mul_lt_mul_of_pos_left h ha)

theorem feasible_simple (h : StrictlyFeasible (matrix P)) (i : I) : (P i).Simple := by
  obtain ⟨w,hw⟩ := h
  by_contra hn
  have h' := strict_pieces P i hn hw (decompose (walk_flow (P i)))
  simp at h'

/-- Lemma 3.7 for every finite family, with no simplicity or size premise. -/
theorem lemma_3_7 [Fintype I] : Strong P ↔ StrictlyFeasible (matrix P) :=
  ⟨complete_graph, fun h => feasible_strong (feasible_simple P h) h⟩

end UniqueShortestPaths
