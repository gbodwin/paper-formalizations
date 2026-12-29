import Spanning.ShuffleCore

namespace Spanning.Shuffle
open Finset
variable {V : Type} [DecidableEq V]

theorem rolls_card (d : ℕ) : (rolls d d).card = d.factorial := by
  induction d with
  | zero => simp [rolls]
  | succ d ih =>
    rw [rolls,card_image_of_injective,card_product,card_range,Nat.succ_sub_one,ih,Nat.factorial_succ]
    rintro ⟨x,xs⟩ ⟨y,ys⟩ e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2

def perms (xs : List V) := xs.permutations.toFinset

theorem perms_card {xs : List V} (nd : xs.Nodup) : (perms xs).card = xs.length.factorial := by
  rw [perms,List.toFinset_card_of_nodup (List.nodup_permutations xs nd),List.length_permutations]

theorem perms_mem {xs ys : List V} : ys ∈ perms xs ↔ ys.Perm xs := by
  rw [perms,List.mem_toFinset,List.mem_permutations]

theorem uniform {xs : List V} (nd : xs.Nodup) :
    (rolls xs.length xs.length).image (emit xs) = perms xs := by
  apply eq_of_subset_of_card_le
  · intro ys h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact perms_mem.mpr (emit_perm ht)
  · rw [card_image_of_injOn (emit_inj nd),rolls_card,perms_card nd]

omit [DecidableEq V] in
theorem lazy_take (xs : List V) (t : List ℕ) (k : ℕ) :
    emit xs (t.take k) = (emit xs t).take k := by
  induction k generalizing xs t with
  | zero => simp [emit]
  | succ k ih =>
    cases t with
    | nil => simp [emit]
    | cons i is =>
      rw [List.take_succ_cons,emit,emit]
      split
      · rw [List.take_succ_cons,ih]
      · simp

end Spanning.Shuffle
