import OnlineReachabilityPreservers.DiamondLoss

/-! Keep one parity of whole blocks. Two positions less than a block
apart then necessarily belong to the same block. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset MixedBlock
variable {n p W : ℕ} {rows kept : Fin p → List (Fin n)}

theorem parity_close {x y : ℕ} (pos : 0 < W) (lt : x < y) (near : y < x+W)
    (same : x/W%2 = y/W%2) : x/W = y/W := by
  have lo : x/W ≤ y/W := Nat.div_le_div_right lt.le
  have hi : y/W ≤ (x+W)/W := Nat.div_le_div_right near.le
  rw [Nat.add_div_right _ pos] at hi
  omega

theorem pick_parity (rows kept : Fin p → List (Fin n)) (nd : ∀ i, (kept i).Nodup)
    (E : Finset (Fin p × Fin n)) (W : ℕ) :
    ∃ T : Fin p → Finset (Fin n), (∀ i x, x ∈ T i → x ∈ kept i ∧ (i,x) ∉ E) ∧
      (∀ i x y, x ∈ T i → y ∈ T i →
        (rows i).idxOf x/W%2 = (rows i).idxOf y/W%2) ∧
      (∑ i, (kept i).length) ≤ E.card + 2*∑ i, (T i).card := by
  let U := pieceIncidences kept univ \ E
  let f (t : Fin p × Fin n) : Fin 2 := ⟨(rows t.1).idxOf t.2/W%2,by omega⟩
  let A (c : Fin 2) := U.filter fun t => f t = c
  obtain ⟨c,_,best⟩ := exists_max_image (univ : Finset (Fin 2)) (fun c => (A c).card) univ_nonempty
  let T (i : Fin p) := univ.filter fun x => (i,x) ∈ A c
  have on {i x} (h : x ∈ T i) : (i,x) ∈ U ∧ f (i,x) = c :=
    mem_filter.mp (mem_filter.mp h).2
  refine ⟨T,fun i x hx => ?_,fun i x y hx hy => ?_,?_⟩
  · obtain ⟨m,e⟩ := mem_sdiff.mp (on hx).1
    exact ⟨(mem_pieceIncidences.mp m).2,e⟩
  · exact congrArg Fin.val ((on hx).2.trans (on hy).2.symm)
  have bound := sum_le_sum best
  change (∑ b, (A b).card) ≤ ∑ _b : Fin 2, (A c).card at bound
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at bound
  have eq : A c = cells T := by
    ext ⟨i,x⟩
    simp [cell_mem,T]
  rw [← pieceIncidences_card nd,← cell_count,← eq]
  have sub : pieceIncidences kept univ ⊆ E ∪ U := by
    intro t ht
    by_cases h : t ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩)
  apply (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  rw [card_eq_sum_card_fiberwise (f := f) (s := U) (t := univ) (fun _ _ => mem_univ _)]
  exact bound

end OnlineReachabilityPreservers.Detour
