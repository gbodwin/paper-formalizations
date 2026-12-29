import SubsetFT.OneCut
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

def SplitCost (F : Plan n A) (W X S : Hit.V n) (P : Fin n → Fin n → Prop)
    (K : Nat) (U V : Edges n) :=
  U.length ≤ K*rate W.length X.length ∧
  V.length ≤ rate W.length (X.length*S.length) ∧ Handles F X S P (U ++ V)

/-- X₁, one common deletion graph per exceptional terminal. -/
theorem individual (scope : Scope F W X S P) (fit : X.length ≤ W.length)
    (E : Hit.V n) (sub : E ⊆ S) :
    ∃ U, U.length ≤ E.length*rate W.length X.length ∧ Handles F X E P U := by
  obtain ⟨U,l,h⟩ := bundle E (fun t D => t ∈ E → Handles F X [t] P D)
    (rate W.length X.length) (by
      intro t
      by_cases ht : t ∈ E
      · have sc : Scope F W X [t] P := by
          intro x hx v hv
          obtain rfl := List.mem_singleton.mp hv
          exact scope x hx _ (sub ht)
        obtain ⟨Z,l,h⟩ := oneCut sc fit (fun v => v ∈ X ∧ F.anc v t) (by
          intro x hx v hv xt
          obtain rfl := List.mem_singleton.mp hv
          exact ⟨⟨hx,xt⟩,fun _ _ bad e => bad e.2⟩)
        exact ⟨Z,by simpa using l,fun _ => h⟩
      exact ⟨[],Nat.zero_le _,fun e => False.elim (ht e)⟩)
  refine ⟨U,l,?_⟩
  intro x hx t ht r
  obtain ⟨_,sub,k⟩ := h t ht
  exact growGoal sub (k ht x hx t List.mem_cons_self r)

/-- X₂, the whole block is deleted for the common targets.
The two estimates also apply to any printed block with these incidence properties. -/
theorem twoCases (scope : Scope F W X S P) (fit : X.length ≤ W.length)
    (E C : Hit.V n) (ex : E ⊆ S) (small : E.length ≤ K)
    (co : C ⊆ S) (le : C.length ≤ S.length)
    (common : ∀ x, x ∈ X → ∀ t, t ∈ C → F.anc x t)
    (both : ∀ x, x ∈ X → ∀ t, t ∈ S → F.anc x t → t ∈ E ∨ t ∈ C) :
    ∃ U V, SplitCost F W X S P K U V := by
  obtain ⟨U,lu,hu⟩ := individual scope fit E ex
  have sc : Scope F W X C P := fun x hx t ht => scope x hx t (co ht)
  obtain ⟨V,lv,hv⟩ := oneCut sc fit (fun v => v ∈ X)
    (fun _ hx t ht _ => ⟨hx,fun v _ bad h => bad (common v h t ht)⟩)
  have mono : (X.length*C.length).sqrt ≤ (X.length*S.length).sqrt := by
    have bound := Nat.le_trans (Nat.sqrt_le _) (Nat.mul_le_mul_left X.length le)
    exact Nat.le_of_not_gt fun a => Nat.not_le_of_gt (Nat.lt_succ_sqrt _)
      (Nat.le_trans (Nat.mul_self_le_mul_self_iff.mpr a) bound)
  refine ⟨U,V,Nat.le_trans lu (Nat.mul_le_mul_right _ small),
    Nat.le_trans lv (Nat.mul_le_mul_left _ mono),?_⟩
  intro x hx t ht p
  by_cases xt : F.anc x t
  · rcases both x hx t ht xt with a|b
    · exact growGoal (fun _ h => List.mem_append_left _ h) (hu x hx t a p)
    exact growGoal (fun _ h => List.mem_append_right _ h) (hv x hx t b p)
  rintro _ ⟨_,w,k⟩
  obtain ⟨_,q,d⟩ := easy (F := F) (Z := U ++ V) xt w
  exact ⟨_,q,le_trans d k⟩
end SubsetFT.Costs
