import SubsetFT.UnitRanks
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
variable {x t : Fin n} {h : A → Nat}

abbrev Needed (F : Plan n A) (x t : Fin n) :=
  Relevant F.G (tree F.G F.p) F.w F.s t (.vertex x)

/-- A boundary list records the actual direct jump, or exactly the two
arcs bracketing the nonempty partial detour. m counts internal vertices. -/
def Boundary (F : Plan n A) (h : A → Nat) (x t : Fin n) (D : Edges n) (m : Nat) :=
  (¬Needed F x t ∧ D = [] ∧ m = 0) ∨
  (Needed F x t ∧ ∃ u v a c, pre F x u ∧ post F x t v ∧
    Walk (cut (tree F.G F.p) (.vertex x)) F.w F.s u a ∧ Best F.G F.w F.s u a ∧
    Walk (cut (tree F.G F.p) (.vertex x)) F.w v t c ∧ Best F.G F.w v t c ∧
    ((F.C x u v ∧ Best (F.C x) F.w F.s t (a+F.w u v+c) ∧ D = [(u,v)] ∧ m = 0) ∨
     ∃ i j d, F.C x u i ∧ off F t i ∧ Walk (F.J t) F.w i j d ∧ off F t j ∧
      F.C x j v ∧ Best (F.C x) F.w F.s t (a+F.w u i+d+(F.w j v+c)) ∧
      D = [(u,i),(j,v)] ∧ m = h d + 1))

theorem record (F : Plan n A) (h : A → Nat) (x t : Fin n) :
    ∃ D m, Boundary F h x t D m := by
  by_cases rel : Needed F x t
  · have xt : F.anc x t := belongs (dV := true) F.pos F.out rel
    have ne : F.s ≠ t := by
      intro eq
      subst t
      exact rel.2 ⟨0,⟨.nil,fun _ w => w.ge F.pos⟩,.nil⟩
    obtain ⟨_,w⟩ := rel.1
    have ns : F.s ≠ x := by
      have q := w.flip
      cases q with
      | nil => exact False.elim (ne rfl)
      | step _ e => exact e.2.1
    have nt : t ≠ x := by
      cases w with
      | nil => exact False.elim (ne rfl)
      | step _ e => exact e.2.2
    obtain ⟨u,v,a,c,pr,po,l,b,r,k,z⟩ := Select.lemma24 xt ns nt w
    rcases z with ⟨e,d⟩|⟨i,j,d,e,f,g,o,q,y,_⟩
    · exact ⟨_,_,.inr ⟨rel,u,v,a,c,pr,po,l,b,r,k,.inl ⟨e,d,rfl,rfl⟩⟩⟩
    exact ⟨_,_,.inr ⟨rel,u,v,a,c,pr,po,l,b,r,k,.inr ⟨i,j,d,e,f,g,o,q,y,rfl,rfl⟩⟩⟩
  exact ⟨_,_,.inl ⟨rel,rfl,rfl⟩⟩

theorem slots {D : Edges n} {m : Nat} (r : Boundary F h x t D m) : D.length ≤ 2 := by
  rcases r with ⟨_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,rfl,_⟩⟩ <;> simp
end SubsetFT.Costs
