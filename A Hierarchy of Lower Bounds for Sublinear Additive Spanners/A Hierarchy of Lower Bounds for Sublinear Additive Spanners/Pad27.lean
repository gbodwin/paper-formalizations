import Dummies27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Dummy
theorem enlarge {q k : ℕ} (w : Census l k V X q) (t : ℕ) :
    Census l k (Ext V t) (X ⊕ Fin t) q := by
  obtain ⟨a,b,A,B,g,e,p,⟨L⟩,o,⟨I,c,x,y,r,h,v⟩,Z,tag,u⟩ := w
  refine ⟨_,_,_,pad B t,?_,by rw [Finset.card_image_of_injective _ (inject t),e],?_,?_,?_,?_,
    Z,Sum.elim tag (fun _ => none),?_⟩
  · rintro (x|x) (y|y) h
    · exact g x y (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    exact Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).1
  · intro f j m s z h
    obtain ⟨x,y,rfl,rfl,d⟩ := h
    exact (p (f ∘ pair t) (j ∘ pair t) (fun z => m _) x y d).imp
      (fun b => ⟨x,y,rfl,rfl,b⟩) (fun b => ⟨x,y,rfl,rfl,b⟩)
  · refine ⟨Sum.elim L.H (fun z => if z.1 then dist l 1 k else 0),?_,?_,?_⟩
    · rintro (x|x)
      · exact L.lo _
      rfl
    · rintro (x|x)
      · exact L.hi _
      rfl
    rintro f _ _ ⟨x,y,rfl,rfl,m⟩
    exact L.lip _ _ _ m
  · intro z m i s w r j
    obtain ⟨q,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨x,rfl,p⟩ := project (E:=allEdges B) (x:=a q.1) (y:=b q.2) r
    obtain ⟨y,rfl,z⟩ := project (E:=allEdges B) (x:=a q.1) (y:=b q.2) j
    exact congrArg Sum.inl (o q h i x y p z)
  · refine ⟨I,c,fun j => Sum.inl (x j),fun j => Sum.inl (y j),r,
      fun j => ⟨fun e => (h j).1 (Sum.inl.inj e),_,_,rfl,rfl,(h j).2⟩,?_⟩
    intro i j b
    apply v
    simpa [Sym2.eq_iff] using b
  intro z m
  obtain ⟨q,h,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨U,a1,a2⟩ := u q h
  refine ⟨U,a1,fun j => (a2 j).trans ?_⟩
  constructor
  · rintro ⟨x,i,e,d,b1,b2⟩
    exact ⟨.inl x,i,e,d,push b1,push b2⟩
  rintro ⟨x,i,e,p⟩
  obtain ⟨y,rfl,b⟩ := project (E:=allEdges B) (x:=a q.1) (y:=b q.2) p
  exact ⟨_,_,e,b⟩
end Dummy

end Tower
end
