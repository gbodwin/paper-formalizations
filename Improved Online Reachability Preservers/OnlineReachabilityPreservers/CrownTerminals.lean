import OnlineReachabilityPreservers.BeaconCount
import OnlineReachabilityPreservers.DetourHalf

/-! At each vertex pay for the last D+h+1 rows with a long suffix. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Crown
open Finset
open Arc (wide later)
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}

open scoped Classical in
/-- Only cycles whose other rows arrive earlier need to be counted. -/
noncomputable def far (rows : Fin p → List V) (h D L : ℕ) :=
  (univ : Finset (Fin p × V)).filter fun t =>
    D+h+1 ≤ (Arc.later rows (L+h) t.1 t.2).card ∧
    ∃ x a, Before rows t.1 x t.2 ∧ Route rows t.2 x a ∧ a.Nodup ∧
      (∀ r ∈ a, r < t.1) ∧ a.length ≤ h

theorem loss (rows : Fin p → List V) (h D L : ℕ) :
    ∃ E : Finset (Fin p × V), E.card ≤ p*(L+h) + Fintype.card V*(D+h+1) + (far rows h D L).card ∧
      ∀ i x y a, (i,y) ∉ E → Before rows i x y → Route rows y x a → a.Nodup →
        (∀ r ∈ a, r < i) → a.length ≤ h → False := by
  classical
  let tail (i) := ((rows i).drop ((rows i).length-(L+h))).toFinset.image (fun y => (i,y))
  let low (y : V) := (wide rows (L+h) y).filter fun i => (later rows (L+h) i y).card < D+h+1
  let pack (y) := (low y).image (fun i => (i,y))
  have cost : (univ.biUnion tail).card ≤ p*(L+h) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => L+h) ?_).trans (by simp)
    intro i _
    apply card_image_le.trans
    apply (List.toFinset_card_le _).trans
    rw [List.length_drop]
    omega
  have pay : (univ.biUnion pack).card ≤ Fintype.card V*(D+h+1) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D+h+1) ?_).trans (by simp)
    intro y _
    apply card_image_le.trans
    by_cases hit : (low y).Nonempty
    · let i := (low y).min' hit
      have sub : low y ⊆ insert i (later rows (L+h) i y) := by
        intro j m
        have le : i ≤ j := min'_le _ j m
        rcases le.eq_or_lt with e|lt
        · exact mem_insert.mpr (.inl e.symm)
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp m).1,lt⟩))
      have bound : (later rows (L+h) i y).card < D+h+1 := (mem_filter.mp (min'_mem _ hit)).2
      exact (card_le_card sub).trans ((card_insert_le ..).trans bound)
    simp [not_nonempty_iff_eq_empty.mp hit]
  refine ⟨univ.biUnion tail ∪ univ.biUnion pack ∪ far rows h D L,
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add cost pay)) le_rfl),?_⟩
  intro i x y a off step back nd out len
  simp only [mem_union,not_or] at off
  have rich : D+h+1 ≤ (later rows (L+h) i y).card := by
    by_contra! small
    have on := step.2.1
    rw [← List.take_append_drop ((rows i).length-(L+h)) (rows i),List.mem_append] at on
    rcases on with pre|post
    · apply off.1.2
      have bound : i ∈ wide rows (L+h) y := mem_filter.mpr ⟨mem_univ _,pre⟩
      exact mem_biUnion.mpr ⟨y,mem_univ _,mem_image_of_mem _ (show i ∈ low y from
        mem_filter.mpr ⟨bound,small⟩)⟩
    exact off.1.1 (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr post)⟩)
  exact off.2 (mem_filter.mpr ⟨mem_univ _,rich,x,a,step,back,nd,out,len⟩)

end OnlineReachabilityPreservers.Detour.Crown
