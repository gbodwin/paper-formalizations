import Spanning.ShuffleCount
import Spanning.Paint

namespace Spanning.Shuffle
open Finset
variable {V : Type} [DecidableEq V] {A : Finset V} {xs : List V} {k : ℕ}

theorem as_set (nd : xs.Nodup) : perms xs = perms xs.toFinset.toList := by
  have p := perms_mem.mp ((perms_finset ..).mpr (show xs.Nodup ∧ xs.toFinset = xs.toFinset from ⟨nd,rfl⟩))
  ext ys
  rw [perms_mem,perms_mem]
  exact ⟨fun h => h.trans p,fun h => h.trans p.symm⟩

def row (xs : List V) (k : ℕ) (t : List ℕ) := (emit xs (t.take k)).toFinset

theorem row_safe (nd : xs.Nodup) (k : ℕ) {t : List ℕ} (ok : t ∈ rolls xs.length xs.length) :
    row xs k t ∈ draw xs.toFinset k := by
  have p := emit_perm ok
  rw [draw,mem_powersetCard,row,lazy_take]
  constructor
  · intro y h
    exact List.mem_toFinset.mpr (p.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp h)))
  · rw [List.toFinset_card_of_nodup ((p.nodup_iff.mpr nd).take),List.length_take,p.length_eq,
      List.toFinset_card_of_nodup nd]

omit [DecidableEq V] in
theorem take_cut (ys : List V) (k : ℕ) : ys.take (min k ys.length) = ys.take k := by
  rcases le_total k ys.length with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,List.take_length,List.take_of_length_le h]

theorem row_count (nd : xs.Nodup) (ok : A ∈ draw xs.toFinset k) :
    ((rolls xs.length xs.length).filter fun t => row xs k t = A).card =
      (min k xs.length).factorial * (xs.length-min k xs.length).factorial := by
  obtain ⟨sub,len⟩ := mem_powersetCard.mp ok
  rw [List.toFinset_card_of_nodup nd] at len
  have eq : ((rolls xs.length xs.length).filter fun t => row xs k t = A).image (emit xs) =
      fixed xs.toFinset (min k xs.length) A := by
    rw [fixed,← as_set nd,← uniform nd]
    ext ys
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨t,h,rfl⟩
      obtain ⟨a,b⟩ := mem_filter.mp h
      refine ⟨mem_image_of_mem _ a,?_⟩
      rw [row,lazy_take] at b
      rw [← (emit_perm a).length_eq,take_cut]
      exact b
    · rintro ⟨q,h⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp q
      refine ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩
      rw [← (emit_perm ht).length_eq,take_cut] at h
      rwa [row,lazy_take]
  rw [← card_image_of_injOn (emit_inj nd |>.mono (coe_subset.mpr (filter_subset _ _))),eq,
    fixed_card sub len,List.toFinset_card_of_nodup nd]

end Spanning.Shuffle
