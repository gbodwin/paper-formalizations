import SubsetFT.GroupBoundary
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

theorem atDrop {i j : Nat} (hi : i < S.length) (le : j ≤ i) :
    S[i] ∈ S.drop j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have len : d < (S.drop j).length := by rw [List.length_drop];omega
  exact List.mem_iff_getElem.mpr ⟨d,len,List.getElem_drop⟩

theorem atSlice {i j k : Nat} (hi : i < S.length) (le : j ≤ i) (lt : i < k) :
    S[i] ∈ (S.drop j).take (k-j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have len : d < ((S.drop j).take (k-j)).length := by rw [List.length_take,List.length_drop];omega
  exact List.mem_iff_getElem.mpr ⟨d,len,by rw [List.getElem_take,List.getElem_drop]⟩

/-- The actual exception set can be the entire preceding group. No charge
for earlier groups. All later groups use the same deletion graph. -/
theorem exactGroups (sorted : Ordered F X S) (pk : 0 < K) (q : Nat) :
    let B := part (band F.anc S K) X q
    let lo := S.length-(q+1)*K
    let hi := S.length-q*K
    let E := (S.drop lo).take (hi-lo)
    let C := S.drop hi
    E.length ≤ K ∧
    (∀ x, x ∈ B → ∀ t, t ∈ C → F.anc x t) ∧
    (∀ x, x ∈ B → ∀ t, t ∈ S → F.anc x t → t ∈ E ∨ t ∈ C) := by
  intro B lo hi E C
  have bounds : ∀ x, x ∈ B → x ∈ X ∧ q*K ≤ (targets F.anc S x).length ∧
      (targets F.anc S x).length < (q+1)*K := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    have h : (targets F.anc S x).length / K = q := eq_of_beq b
    exact ⟨a,(Nat.le_div_iff_mul_le pk).mp (Nat.le_of_eq h.symm),
      (Nat.div_lt_iff_lt_mul pk).mp (by omega)⟩
  refine ⟨?_,?_,?_⟩
  · unfold E hi lo
    rw [List.length_take,Nat.succ_mul]
    omega
  · intro x hx t ht
    obtain ⟨a,b,_⟩ := bounds x hx
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp ht
    unfold C at *
    rw [List.getElem_drop]
    apply (suffixCount (sorted x a) _).mpr
    unfold hi
    omega
  intro x hx t ht xt
  obtain ⟨a,_,b⟩ := bounds x hx
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp ht
  have := (suffixCount (sorted x a) l).mp xt
  by_cases z : hi ≤ i
  · exact .inr (atDrop l z)
  exact .inl (atSlice l (by unfold lo;omega) (Nat.lt_of_not_ge z))

theorem sortedCase (sorted : Ordered F X S) (pk : 0 < K) (q : Nat)
    (scope : Scope F W X S P) (fit : X.length ≤ W.length) :
    ∃ U V, SplitCost F W (part (band F.anc S K) X q) S P K U V := by
  obtain ⟨k,c,b⟩ := exactGroups sorted pk q
  exact twoCases (fun x hx => scope x (List.mem_filter.mp hx).1)
    (Nat.le_trans (List.length_filter_le _ _) fit) _ _
    ((List.take_subset _ _).trans (List.drop_subset _ _)) k (List.drop_subset _ _)
    (by rw [List.length_drop];omega) c b
end SubsetFT.Costs
