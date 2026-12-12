import OnlineReachabilityPreservers.RavelPool

/-! Count each group of potential landing points just once per source position. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p L : ℕ} {rows : Fin p → List (Fin n)}

/-- Only the endpoints missed by the two-score compatibility test
contribute to the sum. -/
noncomputable def support (rows : Fin p → List (Fin n)) (L : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun a => a.2 ∈ rest rows L a.1

noncomputable def charge (rows : Fin p → List (Fin n)) (L : ℕ) :=
  ∑ a ∈ support rows L, (lower rows L a.1 a.2).card

namespace Pool
variable {J : Type} [LinearOrder J] [Fintype J] (a : Pool rows L J)

omit [Fintype J] in
noncomputable def ban (t : J × Fin n) := lower rows L (a.parent t.1) t.2

theorem project :
    ∀ f : Fin p × Fin n → ℕ, (∑ t ∈ pieceIncidences a.parts univ, f (a.parent t.1,t.2)) ≤
      ∑ z ∈ support rows L, f z := by
  let π (t : J × Fin n) := (a.parent t.1,t.2)
  have inj : Set.InjOn π ↑(pieceIncidences a.parts univ) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj same
    obtain ⟨e,h⟩ := Prod.mk.inj same
    exact Prod.ext (a.identify e (mem_pieceIncidences.mp hi).2 (mem_pieceIncidences.mp hj).2 (.inl h)) h
  have into : (pieceIncidences a.parts univ).image π ⊆ support rows L := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(a.mark (mem_pieceIncidences.mp ht).2).1⟩
  intro f
  have le := sum_le_sum_of_subset (f := f) into
  rw [sum_image inj] at le
  exact le

theorem bounds (nd : ∀ i, (rows i).Nodup) :
    (∑ j, (a.parts j).length) ≤ (∑ i, (rows i).length) ∧
    (∑ t ∈ pieceIncidences a.parts univ, (a.ban t).card) ≤ charge rows L := by
  have small : support rows L ⊆ pieceIncidences rows univ := by
    intro z hz
    exact mem_pieceIncidences.mpr ⟨mem_univ _,List.mem_toFinset.mp
      (mem_sdiff.mp (mem_filter.mp hz).2).1⟩
  refine ⟨?_,a.project (fun z => (lower rows L z.1 z.2).card)⟩
  have h := a.project (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,pieceIncidences_card (fun j => (a.sub j).nodup (nd _))] at h
  exact h.trans ((card_le_card small).trans_eq (pieceIncidences_card nd univ))

end Pool
end OnlineReachabilityPreservers.Ravel
