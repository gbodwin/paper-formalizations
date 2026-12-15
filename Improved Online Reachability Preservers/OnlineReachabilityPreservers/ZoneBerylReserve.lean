import OnlineReachabilityPreservers.ZoneBerylPool

/-! Reserve rows in order. Earlier choices alone determine the deficit of each row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical
variable {C : Finset (Fin p)} {T : ℕ}

noncomputable def deficit (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) (j : Fin p) :=
  (rows j).toFinset.filter fun z => (pool rows C z j).card < T

theorem unchanged (rows : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) (le : j ≤ i) :
    deficit rows (insert i C) T j = deficit rows C T j := by
  have same (z) : pool rows (insert i C) z j = pool rows C z j := by
    ext r
    by_cases eq : r = i
    · simp [pool,eq,le.not_gt]
    simp [pool,eq]
  simp only [deficit,same]

theorem reserve (rows : Fin p → List (Fin n)) (T : ℕ) (A : Finset (Fin p)) :
    ∃ C ⊆ A, ∀ j ∈ A, j ∈ C ↔ (rows j).length ≤ 7*(deficit rows C T j).card := by
  refine Finset.strongInductionOn A ?_
  intro A ih
  by_cases hit : A.Nonempty
  · let i := A.max' hit
    have m : i ∈ A := max'_mem _ _
    obtain ⟨C,sub,ok⟩ := ih _ (erase_ssubset m)
    have inc := sub.trans (erase_subset _ _)
    by_cases add : (rows i).length ≤ 7*(deficit rows C T i).card
    · refine ⟨insert i C,insert_subset m inc,fun j on => ?_⟩
      rw [unchanged rows C T (show j ≤ i from le_max' _ _ on),mem_insert]
      by_cases eq : j = i
      · subst j
        simp [add]
      rw [or_iff_right eq,ok j (mem_erase.mpr ⟨eq,on⟩)]
    refine ⟨C,inc,fun j on => ?_⟩
    by_cases eq : j = i
    · subst j
      have off : i ∉ C := fun a => (mem_erase.mp (sub a)).1 rfl
      simp [off,add]
    exact ok j (mem_erase.mpr ⟨eq,on⟩)
  exact ⟨∅,empty_subset _,fun j on => (hit ⟨j,on⟩).elim⟩

theorem bill (free : HalfBridgeFree (Before rows) 6) (C : Finset (Fin p)) (T : ℕ) :
    (∑ i ∈ C, (deficit rows C T i).card) ≤ n*(2*T+1) := by
  let B (z) := (poor rows C T z).image fun i => (i,z)
  have sub : MixedBlock.cells (fun i => if i ∈ C then deficit rows C T i else ∅) ⊆
      univ.biUnion B := by
    rintro ⟨i,z⟩ m
    have d := MixedBlock.cell_mem.mp m
    by_cases a : i ∈ C
    · simp [a,deficit,mem_filter,List.mem_toFinset] at d
      exact mem_biUnion.mpr ⟨z,mem_univ _,mem_image_of_mem _ (show i ∈ poor rows C T z from
        mem_filter.mpr ⟨a,d⟩)⟩
    simp [a] at d
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul _ B (2*T+1)
    fun z _ => card_image_le.trans (column free z))
  rw [MixedBlock.cell_count] at le
  simpa [apply_ite Finset.card,← sum_filter] using le

end OnlineReachabilityPreservers.Detour.Beryl
