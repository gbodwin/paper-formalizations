import SubsetFT.ChosenTree
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

/-- The order used on lines 726–730, expressed on the chain of faults:
for every x the terminals below x form a suffix. -/
def Ordered (F : Plan n A) (X S : Hit.V n) :=
  ∀ x, x ∈ X → S.Pairwise (fun s t => F.anc x s → F.anc x t)

theorem order (F : Plan n A) (chain : Chain F X) (nx : X.Nodup) (S : Hit.V n) :
    ∃ T, T.Perm S ∧ Ordered F X T := by
  classical
  let R := fun t => X.filter fun x => decide (F.anc x t)
  let cmp := fun u v => decide ((R u).length ≤ (R v).length)
  have tr : ∀ u v w, cmp u v = true → cmp v w = true → cmp u w = true := by
    simp only [cmp,decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans
  have tot : ∀ u v, (cmp u v || cmp v u) = true := by simp [cmp,Nat.le_total]
  refine ⟨_,List.mergeSort_perm S cmp,?_⟩
  intro x hx
  apply (List.pairwise_mergeSort tr tot S).imp
  intro u v h xu
  have le : (R u).length ≤ (R v).length := of_decide_eq_true h
  apply Classical.byContradiction
  intro bad
  have miss : x ∉ R v := fun l => bad (of_decide_eq_true (List.mem_filter.mp l).2)
  have nd : (R v).Nodup := nx.sublist List.filter_sublist
  have bound := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (l₂ := R u) (by
    intro y m
    rcases List.mem_cons.mp m with rfl|a
    · exact List.mem_filter.mpr ⟨hx,decide_eq_true xu⟩
    obtain ⟨hy,e⟩ := List.mem_filter.mp a
    have yv : F.anc y v := of_decide_eq_true e
    rcases chain x hx y hy with xy|yx
    · exact False.elim (bad (xy.trans yv))
    exact List.mem_filter.mpr ⟨hy,decide_eq_true (yx.trans xu)⟩)
  rw [List.length_cons] at bound
  omega

theorem suffixCount {x : Fin n} (sorted : S.Pairwise (fun s t => F.anc x s → F.anc x t))
    {i : Nat} (hi : i < S.length) :
    F.anc x S[i] ↔ S.length-i ≤ (targets F.anc S x).length := by
  classical
  induction S generalizing i with
  | nil => simp at hi
  | cons s S ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases hs : F.anc x s
    · have all : ∀ t, t ∈ s::S → F.anc x t := fun t ht =>
        (List.mem_cons.mp ht).elim (fun e => e.symm ▸ hs) (fun h => head t h hs)
      have eq : targets F.anc (s::S) x = s::S :=
        List.filter_eq_self.mpr (fun t h => decide_eq_true (all t h))
      rw [eq]
      exact iff_of_true (all _ (List.getElem_mem hi)) (Nat.sub_le _ _)
    have eq : targets F.anc (s::S) x = targets F.anc S x := by simp [targets,hs]
    rw [eq]
    cases i with
    | zero =>
      have z : (targets F.anc S x).length ≤ S.length := List.length_filter_le _ _
      simp [hs,Nat.not_le.mpr (Nat.lt_succ_of_le z)]
    | succ i =>
      rw [List.getElem_cons_succ,List.length_cons,Nat.succ_sub_succ]
      exact ih tail (Nat.lt_of_succ_lt_succ hi)
end SubsetFT.Costs
