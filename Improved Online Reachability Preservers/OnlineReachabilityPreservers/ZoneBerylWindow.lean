import OnlineReachabilityPreservers.ZoneBerylGreedy

/-! Reserve L terminal positions on each path and D later paths per vertex. Only the earlier contacts are considered for the greedy construction. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest Arc

def Eligible (rows : Fin p → List (Fin n)) (D L : ℕ) (t : Cell n p) :=
  t.1 ∈ wide rows L t.2 ∧ D ≤ (later rows L t.1 t.2).card

theorem window (rows : Fin p → List (Fin n)) (D L : ℕ) :
    ∃ A ⊆ pieceIncidences rows univ, (pieceIncidences rows univ).card ≤ A.card + (p*L+n*D) ∧
      ∀ v ∈ A, Eligible rows D L v := by
  classical

  let tail (i) := ((rows i).drop ((rows i).length-L)).toFinset.image (fun y => (i,y))
  let low (y : Fin n) := (wide rows L y).filter fun i => (later rows L i y).card < D
  let pack (y) := (low y).image (fun i => (i,y))
  have cost : (univ.biUnion tail).card ≤ p*L := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => L) ?_).trans (by simp)
    intro i _
    apply card_image_le.trans
    apply (List.toFinset_card_le _).trans
    rw [List.length_drop]
    omega
  have pay : (univ.biUnion pack).card ≤ n*D := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D) ?_).trans (by simp)
    intro y _
    apply card_image_le.trans
    by_cases hit : (low y).Nonempty
    · let i := (low y).min' hit
      have sub : low y ⊆ insert i (later rows L i y) := by
        intro j m
        have le : i ≤ j := min'_le _ j m
        rcases le.eq_or_lt with e|lt
        · exact mem_insert.mpr (.inl e.symm)
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp m).1,lt⟩))
      have bound : (later rows L i y).card < D := (mem_filter.mp (min'_mem _ hit)).2
      exact (card_le_card sub).trans ((card_insert_le ..).trans bound)
    simp [not_nonempty_iff_eq_empty.mp hit]
  let E := univ.biUnion tail ∪ univ.biUnion pack
  refine ⟨pieceIncidences rows univ \ E,sdiff_subset,?_,?_⟩
  · have small : E.card ≤ p*L+n*D := (card_union_le ..).trans (Nat.add_le_add cost pay)
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add le_rfl small)
  rintro ⟨i,y⟩ m
  obtain ⟨inside,out⟩ := mem_sdiff.mp m
  have on : y ∈ rows i := (mem_pieceIncidences.mp inside).2
  have active : i ∈ wide rows L y := by
    rw [← List.take_append_drop ((rows i).length-L) (rows i),List.mem_append] at on
    rcases on with pre|post
    · exact mem_filter.mpr ⟨mem_univ _,pre⟩
    exact (out (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_image_of_mem _ (List.mem_toFinset.mpr post)⟩))).elim
  refine ⟨active,le_of_not_gt fun few => out (mem_union_right _ ?_)⟩
  exact mem_biUnion.mpr ⟨y,mem_univ _,mem_image_of_mem _ (show i ∈ low y from
    mem_filter.mpr ⟨active,few⟩)⟩
end OnlineReachabilityPreservers.Detour.Beryl
