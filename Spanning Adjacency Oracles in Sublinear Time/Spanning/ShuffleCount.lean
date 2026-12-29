import Spanning.ShuffleSplit

namespace Spanning.Shuffle
open Finset
variable {V : Type} [DecidableEq V] {A B : Finset V} {k : ℕ}

noncomputable def fixed (B : Finset V) (k : ℕ) (A : Finset V) :=
  (perms B.toList).filter fun ys => (ys.take k).toFinset = A

theorem fixed_card (sub : A ⊆ B) (len : A.card = k) :
    (fixed B k A).card = k.factorial * (B.card-k).factorial := by
  let W := perms A.toList ×ˢ perms (B \ A).toList
  have how : W.card = k.factorial * (B.card-k).factorial := by
    unfold W
    rw [card_product,perms_card (nodup_toList _),
      perms_card (nodup_toList _),length_toList,length_toList,card_sdiff_of_subset sub,len]
  have left (p : List V × List V) (hp : p ∈ W) : p.1.length = k :=
    (perms_mem.mp (mem_product.mp hp).1).length_eq.trans ((length_toList _).trans len)
  rw [← how]
  refine card_bij' (fun ys _ => (ys.take k,ys.drop k)) (fun p _ => p.1 ++ p.2) ?_ ?_ ?_ ?_
  · intro ys h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have e := split_perm (ys := ys.take k) (zs := ys.drop k) (B := B) (by
      rwa [List.take_append_drop])
    rw [b] at e
    exact mem_product.mpr e
  · intro p h
    obtain ⟨a,b⟩ := mem_product.mp h
    apply mem_filter.mpr
    refine ⟨combined sub a b,?_⟩
    rw [← left p h,List.take_left]
    exact ((perms_finset ..).mp a).2
  · intro ys _
    exact List.take_append_drop .. 
  · intro p h
    rw [← left p h,List.take_left,List.drop_left]

end Spanning.Shuffle
