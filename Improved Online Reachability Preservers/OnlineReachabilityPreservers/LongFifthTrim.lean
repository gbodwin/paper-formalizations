import OnlineReachabilityPreservers.LongFifthLabel

/-! Keep positions with enough later choices in the same block.
Only blocks after the first can incur a loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings Slender
open HalfCrossing (block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L T : ℕ} {src kept : Fin p → List (Fin n)}

theorem trim (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (i : Fin p) (S : Finset (Fin n)) (on : ∀ y ∈ S, y ∈ kept i) (T : ℕ) :
    ∃ good : Finset (Fin n), S.card ≤ good.card + (src i).length/W*T ∧
      ∀ x ∈ good, ∃ f : Fin T ↪ Fin n, ∀ t, Within src kept W i x (f t) ∧ f t ∈ S := by
  classical
  let next (x) := S.filter (Within src kept W i x)
  let bad := S.filter fun x => (next x).card < T
  let f (x : Fin n) := block src W i x - 1
  have positive (y) (hy : y ∈ bad) : 0 < block src W i y := by
    obtain ⟨_,_,_,_,_,_,_,earlier,_⟩ := supply (on y (mem_filter.mp hy).1)
    exact (Nat.zero_le _).trans_lt earlier
  have fit (y) (hy : y ∈ bad) : f y ∈ range ((src i).length/W) := by
    have high : block src W i y ≤ (src i).length/W :=
      Nat.div_le_div_right (List.idxOf_lt_length_of_mem ((sub i).subset (on y (mem_filter.mp hy).1))).le
    rw [mem_range]
    have := positive y hy
    unfold f
    omega
  have small : bad.card ≤ (src i).length/W*T := by
    rw [card_eq_sum_card_fiberwise fit]
    refine (sum_le_sum (g := fun _ => T) ?_).trans (by simp)
    intro j _
    let B := bad.filter fun x => f x = j
    by_cases non : B.Nonempty
    · obtain ⟨x,m,first⟩ := exists_min_image B (kept i).idxOf non
      obtain ⟨hx,ex⟩ := mem_filter.mp m
      obtain ⟨sx,low⟩ := mem_filter.mp hx
      have part : B.erase x ⊆ next x := by
        intro y mem
        obtain ⟨ne,b⟩ := mem_erase.mp mem
        obtain ⟨hy,ey⟩ := mem_filter.mp b
        have sy := (mem_filter.mp hy).1
        refine mem_filter.mpr ⟨sy,?_,?_⟩
        · rcases listBefore_total (paths := kept) (on _ sx) (on _ sy) ne.symm with e|e
          · exact e
          exact False.elim (e.2.2.not_ge (first y b))
        have := positive x hx
        have := positive y hy
        unfold f at ex ey
        omega
      change B.card ≤ T
      have size := card_le_card part
      rw [card_erase_of_mem m] at size
      omega
    change B.card ≤ T
    simp [not_nonempty_iff_eq_empty.mp non]
  refine ⟨S \ bad,by rw [card_sdiff_of_subset (show bad ⊆ S from filter_subset _ _)]; omega,?_⟩
  intro x m
  obtain ⟨onS,off⟩ := mem_sdiff.mp m
  have size : T ≤ (next x).card := le_of_not_gt fun e => off (mem_filter.mpr ⟨onS,e⟩)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin T) (β := ↥(next x)) (by simpa only [Fintype.card_fin,Fintype.card_coe] using size)
  exact ⟨⟨fun t => g t,fun _ _ e => g.injective (Subtype.ext e)⟩,
    fun t => (mem_filter.mp (g t).property).symm⟩

end OnlineReachabilityPreservers.LongFifth
