import PathDiscrepancy.WitnessLayers

/-! Lemma 6.10. A genuine set of paths. Equal rows would force two
incidences of the first and last vertices, contrary to the pair bound. -/
namespace PathDiscrepancy
open Finset
variable {V I : Type*} [DecidableEq V] {P : Finset I} {S : Finset V}
variable {row : I → Finset V} {layer : V → ℕ} {L D : ℕ}

theorem LayeredInput.subrows (h : LayeredInput P S row layer L D)
    {T : Finset I} (sub : T ⊆ P) : LayeredInput T S row layer L D := by
  have mono : ∀ u v, gram T (bitMatrix row) u v ≤ gram P (bitMatrix row) u v :=
    fun _ _ => sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  refine ⟨fun i hi => h.inside i (sub hi),fun i hi => h.length i (sub hi),h.levels,
    fun i hi => h.inj i (sub hi),fun x hx => (mono _ _).trans (h.diag x hx),?_⟩
  exact fun i hi u hu v hv => (Nat.mul_le_mul_left _ (mono u v)).trans
    (h.pair i (sub hi) u hu v hv)

theorem LayeredInput.all_levels (h : LayeredInput P S row layer L D)
    {i : I} (hi : i ∈ P) : (row i).image layer = range L := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (h.levels v (h.inside i hi hv))
  have inj : Set.InjOn layer (row i) := fun _ hx _ hy => h.inj i hi _ hx _ hy
  rw [card_image_of_injOn inj,h.length i hi,card_range]

theorem LayeredInput.distinct (h : LayeredInput P S row layer L D) (big : 2 < L) :
    Set.InjOn row P := by
  classical
  intro i hi j hj eq
  by_contra ne
  have m := h.all_levels hi
  obtain ⟨u,hu,l⟩ := mem_image.mp (show 0 ∈ (row i).image layer by rw [m]; simp; omega)
  obtain ⟨v,hv,r⟩ := mem_image.mp (show L-1 ∈ (row i).image layer by rw [m]; simp; omega)
  have two : 2 ≤ gram P (bitMatrix row) u v := by
    have sub : ({i,j} : Finset I) ⊆ P := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have ju : u ∈ row j := eq ▸ hu
    have jv : v ∈ row j := eq ▸ hv
    unfold gram
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
    simp [ne,bitMatrix,hu,hv,ju,jv]
  have bound := (Nat.mul_le_mul_left _ two).trans (h.pair i hi u hu v hv)
  rw [l,r,gap] at bound
  omega

end PathDiscrepancy
