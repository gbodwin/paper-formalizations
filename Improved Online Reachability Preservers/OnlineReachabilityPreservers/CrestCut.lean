import OnlineReachabilityPreservers.CrestGrid

/-! The excluded labels may be different at every position. Sampling
one coordinate at a time pays once for each type of label. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Detour
open scoped Classical
variable {n p h : ℕ} {K L : Type} [Fintype K] {S T : Finset (Cell n p)}

theorem by_fibers (S : Finset (Cell n p)) : S.card = ∑ i, (fiber S i).card := by
  have same : MixedBlock.cells (fiber S) = S := by
    ext ⟨i,x⟩
    rw [MixedBlock.cell_mem,fiber_mem]
  exact (congrArg card same.symm).trans (MixedBlock.cell_count (fiber S))

theorem pick (S : Finset (Cell n p)) (ph : 0 < h)
    (key : Cell n p → K) (bad : Cell n p → Finset K) (few : ∀ v ∈ S, (bad v).card ≤ h) :
    ∃ T ⊆ S, S.card ≤ (4*h)*T.card ∧
      ∀ v ∈ T, ∀ u ∈ T, key u = key v ∨ key u ∉ bad v := by
  let rows := fun i => (fiber S i).toList
  let E (v) := if v ∈ S then (bad v).erase (key v) else ∅
  have off : ∀ v, key v ∉ E v := by intro v; unfold E; split <;> simp
  have size : ∀ v, (E v).card ≤ h := by
    intro v
    unfold E
    split
    · rename_i on; exact (card_le_card (erase_subset ..)).trans (few v on)
    simp
  obtain ⟨out,sub,low,clear⟩ := cut_incidence key (rows := rows)
    (fun i => nodup_toList _) ph E off size
  let T := pieceIncidences out univ
  have part : T ⊆ S := by
    rintro ⟨i,x⟩ on
    exact fiber_mem.mp (mem_toList.mp ((sub i).subset (mem_pieceIncidences.mp on).2))
  refine ⟨T,part,?_,?_⟩
  · rw [by_fibers,show T.card = ∑ i, (out i).length from
      pieceIncidences_card (fun i => (sub i).nodup (nodup_toList _)) univ]
    simpa only [rows,length_toList] using low
  rintro ⟨i,x⟩ a ⟨j,y⟩ b
  apply or_iff_not_imp_left.mpr
  intro ne hit
  apply clear i x (mem_pieceIncidences.mp a).2 j y (mem_pieceIncidences.mp b).2
  simpa only [E,part a,↓reduceIte] using mem_erase.mpr ⟨ne,hit⟩

theorem pick_many (S : Finset (Cell n p)) (ph : 0 < h)
    (key : L → Cell n p → K) (bad : Cell n p → L → Finset K)
    (few : ∀ v ∈ S, ∀ l, (bad v l).card ≤ h) (D : Finset L) :
    ∃ T ⊆ S, S.card ≤ (4*h)^D.card*T.card ∧
      ∀ v ∈ T, ∀ u ∈ T, ∀ l ∈ D, key l u = key l v ∨ key l u ∉ bad v l := by
  induction D using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | @insert l D off ih =>
    obtain ⟨U,sub,low,good⟩ := ih
    obtain ⟨V,part,gain,ok⟩ := pick U ph (key l) (fun v => bad v l) (fun v m => few v (sub m) l)
    refine ⟨V,part.trans sub,?_,?_⟩
    · rw [card_insert_of_notMem off,pow_succ,mul_assoc]
      exact low.trans (Nat.mul_le_mul_left _ gain)
    intro v a u b t m
    rcases mem_insert.mp m with rfl|on
    · exact ok _ a _ b
    exact good _ (part a) _ (part b) t on

end OnlineReachabilityPreservers.Crest
