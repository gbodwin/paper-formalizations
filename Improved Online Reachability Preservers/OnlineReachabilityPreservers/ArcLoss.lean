import OnlineReachabilityPreservers.ArcCount

/-! At each vertex pay for the last D+3 rows with a long suffix. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}

theorem loss (rows : Fin p → List V) (D L S : ℕ) :
    ∃ E : Finset (Fin p × V), E.card ≤ p*L + Fintype.card V*(D+3) + (far rows D L S).card ∧
      ∀ i x y a, (i,y) ∉ E → Before rows i x y → Route rows y x a → a.Nodup →
        i ∉ a → a.length ≤ 2 → (rows i).idxOf y < (rows i).idxOf x + S := by
  classical
  let tail (i) := ((rows i).drop ((rows i).length-L)).toFinset.image (fun y => (i,y))
  let low (y : V) := (wide rows L y).filter fun i => (later rows L i y).card < D+3
  let pack (y) := (low y).image (fun i => (i,y))
  have cost : (univ.biUnion tail).card ≤ p*L := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => L) ?_).trans (by simp)
    intro i _
    apply card_image_le.trans
    apply (List.toFinset_card_le _).trans
    rw [List.length_drop]
    omega
  have pay : (univ.biUnion pack).card ≤ Fintype.card V*(D+3) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D+3) ?_).trans (by simp)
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
      have h : (later rows L i y).card < D+3 := (mem_filter.mp (min'_mem _ hit)).2
      exact (card_le_card sub).trans ((card_insert_le ..).trans h)
    simp [not_nonempty_iff_eq_empty.mp hit]
  refine ⟨univ.biUnion tail ∪ univ.biUnion pack ∪ far rows D L S,
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add cost pay)) le_rfl),?_⟩
  intro i x y a off step back nd out len
  simp only [mem_union,not_or] at off
  have rich : D+3 ≤ (later rows L i y).card := by
    by_contra! small
    have on := step.2.1
    rw [← List.take_append_drop ((rows i).length-L) (rows i),List.mem_append] at on
    rcases on with pre|post
    · apply off.1.2
      have h : i ∈ wide rows L y := mem_filter.mpr ⟨mem_univ _,pre⟩
      exact mem_biUnion.mpr ⟨y,mem_univ _,mem_image_of_mem _ (show i ∈ low y from
        mem_filter.mpr ⟨h,small⟩)⟩
    exact off.1.1 (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr post)⟩)
  exact lt_of_not_ge fun gap => off.2 (mem_filter.mpr ⟨mem_univ _,rich,x,a,step,gap,back,nd,out,len⟩)

end OnlineReachabilityPreservers.Detour.Arc
