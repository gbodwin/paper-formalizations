import Round21
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Dummy
variable {W : Type}
def padded (E : V → V → Prop) (u v : V ⊕ W) :=
  ∃ x y, u=Sum.inl x ∧ v=Sum.inl y ∧ E x y

theorem pull {E : V → V → Prop} {j : ℕ} {x y : V ⊕ W}
    (p : Walk (padded E) x y j) {u} (e : x=Sum.inl u) :
    ∃ v, y=Sum.inl v ∧ Walk E u v j := by
  induction p generalizing u with
  | nil => exact ⟨_,e,.nil _⟩
  | step h =>
    obtain ⟨a,b,m,n,f⟩ := h
    rw [Sum.inl.inj (e.symm.trans m)];exact ⟨_,n,.step f⟩
  | join _ _ i k =>
    obtain ⟨_,w,h⟩ := i e
    obtain ⟨_,w,g⟩ := k w
    exact ⟨_,w,h.join g⟩

theorem project {E : V → V → Prop} {j : ℕ} {x y : V} {u : V ⊕ W}
    (p : Trace (padded E) (Sum.inl x) (Sum.inl y) d j u) :
    ∃ v, u=Sum.inl v ∧ Trace E x y d j v := by
  obtain ⟨v,a,w⟩ := pull p.2.1 rfl
  obtain ⟨z,b,k⟩ := pull p.2.2 a
  rw [Sum.inl.inj b];exact ⟨_,a,p.1,w,k⟩

theorem push {E : V → V → Prop} {j : ℕ} {x y : V}
    (p : Walk E x y j) : Walk (padded E) (Sum.inl x : V ⊕ W) (.inl y) j :=
  p.map Sum.inl (fun _ _ e => ⟨_,_,rfl,rfl,e⟩)

abbrev Ext (V : Type) (t : ℕ) := V ⊕ (Bool × Fin t)
def port (a : X ↪ V) (b : Bool) (t : ℕ) : (X ⊕ Fin t) ↪ Ext V t :=
  ⟨Sum.elim (fun i => Sum.inl (a i)) (fun i => Sum.inr (b,i)),by
    rintro (x|x) (y|y) e <;> simp at e
    · rw [e]
    rw [e]⟩
def pair (t : ℕ) (z : X × X) : (X ⊕ Fin t) × (X ⊕ Fin t) := (.inl z.1,.inl z.2)
theorem inject (t : ℕ) : Function.Injective (pair (X:=X) t) :=
  fun _ _ e => Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Sum.inl.inj (Prod.mk.inj e).2)

variable {a b : X ↪ V} {A : Finset (X × X)} (B : Basis V a b A d r)
def pad (t : ℕ) : Basis (Ext V t) (port a false t) (port b true t)
    (A.image (pair t)) d r where
  mask f := padded (B.mask (f ∘ pair t))
  sym f x y e := by
    obtain ⟨u,v,g,h,j⟩ := e
    exact ⟨v,u,h,g,B.sym _ _ _ j⟩
  mono f g m x y e := by
    obtain ⟨u,v,i,h,j⟩ := e
    exact ⟨u,v,i,h,B.mono _ _ (fun z => m (pair t z)) _ _ j⟩
  safe f z h e := by
    obtain ⟨v,w,rfl⟩ := Finset.mem_image.mp h
    exact push (B.safe (f ∘ pair t) v w e)
  gap f z h n p := by
    obtain ⟨v,w,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,e,j⟩ := pull p (show _=Sum.inl (a v.1) from rfl)
    obtain rfl : b v.2=u := Sum.inl.inj e
    exact B.gap _ _ w n j
end Dummy

end Tower
end
