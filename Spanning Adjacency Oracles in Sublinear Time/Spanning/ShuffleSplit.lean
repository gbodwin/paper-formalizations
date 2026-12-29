import Spanning.ShuffleLaw

namespace Spanning.Shuffle
open Finset
variable {V : Type} [DecidableEq V] {xs ys zs : List V} {A B : Finset V}

theorem perms_finset (xs : List V) (A : Finset V) :
    xs ∈ perms A.toList ↔ xs.Nodup ∧ xs.toFinset = A := by
  rw [perms_mem]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (nodup_toList A),
      (List.toFinset_eq_of_perm _ _ h).trans (toList_toFinset _)⟩
  · rintro ⟨nd,h⟩
    apply (List.perm_ext_iff_of_nodup nd (nodup_toList A)).mpr
    intro x
    rw [mem_toList,← h,List.mem_toFinset]

theorem combined (sub : A ⊆ B) (a : ys ∈ perms A.toList)
    (b : zs ∈ perms (B \ A).toList) : ys ++ zs ∈ perms B.toList := by
  obtain ⟨nd,h⟩ := (perms_finset ..).mp a
  obtain ⟨nd',h'⟩ := (perms_finset ..).mp b
  apply (perms_finset ..).mpr
  constructor
  · refine List.nodup_append'.mpr ⟨nd,nd',?_⟩
    intro x y z
    have p := List.mem_toFinset.mpr y
    have q := List.mem_toFinset.mpr z
    rw [h] at p
    rw [h'] at q
    exact (mem_sdiff.mp q).2 p
  · rw [List.toFinset_append,h,h']
    ext x
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun e => sub e) And.left,fun h => or_iff_not_imp_left.mpr fun t => ⟨h,t⟩⟩

theorem split_perm (h : ys ++ zs ∈ perms B.toList) :
    ys ∈ perms ys.toFinset.toList ∧ zs ∈ perms (B \ ys.toFinset).toList := by
  obtain ⟨nd,e⟩ := (perms_finset ..).mp h
  obtain ⟨ny,nz,d⟩ := List.nodup_append'.mp nd
  refine ⟨(perms_finset ..).mpr ⟨ny,rfl⟩,(perms_finset ..).mpr ⟨nz,?_⟩⟩
  rw [← e,List.toFinset_append]
  ext x
  simp only [mem_sdiff,mem_union,List.mem_toFinset]
  exact ⟨fun h => ⟨Or.inr h,fun a => d a h⟩,fun h => h.1.resolve_left h.2⟩

end Spanning.Shuffle
