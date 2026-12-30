import Information
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {k : ℕ}
def Realizes (l k : ℕ) (V X : Type) (q : ℕ) :=
  ∃ (a b : X ↪ V) (A : Finset (X × X)) (B : Basis V a b A (dist l 1 k) ((2*l-1)^k)),
    (∀ x y, a x≠b y) ∧ A.card=q ∧ splitMask B ∧ Nonempty (Floor B (dist l 1 k))

theorem initial (l : ℕ) (X : Type) [Fintype X] :
    Realizes l 0 (Bool × X) X (Fintype.card X*Fintype.card X) := by
  unfold Realizes
  rw [show dist l 1 0=1 by simp [dist],pow_zero]
  have e (x y : X) : (false,x)≠(true,y) := by simp
  refine ⟨⟨fun x => (false,x),fun _ _ h => (Prod.mk.inj h).2⟩,
    ⟨fun x => (true,x),fun _ _ h => (Prod.mk.inj h).2⟩,_,complete X,e,by simp,?_,row _ e⟩
  intro f g h x y w
  rcases w with ⟨u,v,_⟩|⟨u,v,_⟩
  · exact (h (x.2,y.2)).imp (fun z => Or.inl ⟨u,v,z⟩) (fun z => Or.inl ⟨u,v,z⟩)
  exact (h (y.2,x.2)).imp (fun z => Or.inr ⟨u,v,z⟩) (fun z => Or.inr ⟨u,v,z⟩)

theorem recurse [Inhabited V] {q : ℕ} (hl : 2≤l) (p : Label F ≃ X) (s : Realizes l k V X q) :
    Realizes l (k+1) (Expanded F F (1*(2*l-1)^(k+1)) V) (Site F F) (F.modulus*F.modulus*q) := by
  obtain ⟨a,b,A,B,sep,rfl,u,⟨L⟩⟩ := s
  let P : Unequal.Ports F F V :=
    ⟨p.toEmbedding.trans a,p.toEmbedding.trans b,fun _ _ => sep _ _⟩
  let t := 1*(2*l-1)^(k+1)
  have ht : 0<t := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have h : (2*l-1)*(dist l 1 k+2*(2*l-1)^k-dist l 1 k) ≤ 2*t := by
    unfold t;rw [pow_succ',← width]
    exact enough (by decide) (by simp)
  unfold Realizes
  rw [← formula]
  generalize he : 1*(2*l-1)^(k+1)=j
  rw [pow_succ']
  subst j
  exact ⟨⟨start F F t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,
    ⟨last F F t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,_,
    promote F F P p p B L le_rfl h (fun _ => rfl) (fun _ => rfl) hl ht,
    fun _ _ e => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj e)).1,number F F p p hl,
    copied F F P B p p u t,⟨nextFloor F F P p p B L le_rfl h
      (fun _ => rfl) (fun _ => rfl) hl ht⟩⟩
end Tower
end
