import SubsetFT.TwoBills
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

theorem optimize {u v : Nat} (fit : K*K ≤ 4*k) (h : Charges K K N k q u v) :
    (u+v)^4 ≤ 75^4*N^4*k^3*q^2 := by
  obtain ⟨l,r⟩ := h
  let B := K*((15*N)^2*k*q)
  have l' : u^2 ≤ 4*B := by
    rw [Nat.mul_pow, Nat.pow_two K] at l
    apply Nat.le_trans l
    apply Nat.le_trans (Nat.mul_le_mul_left K
      (Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ fit)))
    exact Nat.le_of_eq (by unfold B;ac_rfl)
  have sq : (u+v)^2 ≤ 10*B := by
    have m := twice u v
    change v^2 ≤ B at r
    rw [Nat.mul_assoc] at m
    rw [Nat.pow_two] at l' r
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm v u]
    omega
  calc
    (u+v)^4 = ((u+v)^2)^2 := by rw [← Nat.pow_mul]
    _ ≤ (10*B)^2 := Nat.pow_le_pow_left sq _
    _ = 10^2*15^4*N^4*k^2*q^2*(K*K) := by
      unfold B
      simp only [Nat.mul_pow,← Nat.pow_mul, Nat.pow_two K]
      ac_rfl
    _ ≤ 10^2*15^4*N^4*k^2*q^2*(4*k) := Nat.mul_le_mul_left _ fit
    _ = (10^2*15^4*4)*N^4*k^3*q^2 := by rw [show k^3 = k^2*k by rfl];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))

theorem completeChain (chain : Chain F X) (nd : S.Nodup)
    (scope : Scope F W X S P) (fit : X.length ≤ W.length) :
    ∃ Z : Edges n, Z.length^4 ≤ 75^4*W.length^4*S.length^3*X.length^2 ∧ Handles F X S P Z := by
  by_cases empty : S = []
  · subst S;exact ⟨[],by simp,by simp [Handles]⟩
  obtain ⟨K,_,pk,_,lim,sq,_⟩ := threshold (Nat.le_refl S.length) (List.length_pos_iff.mpr empty)
  obtain ⟨U,V,c,h⟩ := estimates chain nd pk lim scope fit
  exact ⟨U++V,by rw [List.length_append];exact optimize sq c,h⟩

/-- The local k is the number of targets in T(y), even for the final bound. -/
theorem weighted25 (F : Plan n A) (y z : Fin n) (X S : Hit.V n)
    (nx : X.Nodup) (nd : S.Nodup) (below : ∀ x, x ∈ X → F.anc y x)
    (above : ∀ x, x ∈ X → F.anc x z) :
    let N := (F.area y).length
    let k := (targets F.anc S y).length
    ∃ Z : Edges n, Z.length^4 ≤ 75^4*N^4*k^3*X.length^2 ∧
      Preserves F.G (keep F.G (Z ++ F.H)) F.w (rootPairs F.s S) (restricted X) := by
  let T := targets F.anc S y
  have sub : X ⊆ F.area y := fun x h => member_branch.mpr (below x h)
  have scope : Scope F (F.area y) X T (fun _ _ => True) := fun x h _ _ _ =>
    .inr (fun _ _ _ xy _ _ => member_branch.mpr ((below x h).trans xy))
  obtain ⟨Z,l,ok⟩ := completeChain (fun x a v b => (above x a).compare (above v b))
    (nd.sublist List.filter_sublist) scope (nx.length_le_of_subset sub)
  refine ⟨Z,l,F.finish ?_⟩
  intro x hx t ht
  by_cases xt : F.anc x t
  · exact ok x hx t (targetMem.mpr ⟨ht,(below x hx).trans xt⟩) trivial
  rintro _ ⟨_,w,h⟩
  obtain ⟨_,r,d⟩ := easy (F := F) (Z := Z) xt w
  exact ⟨_,r,le_trans d h⟩
end SubsetFT.Costs
