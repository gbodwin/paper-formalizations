import Copies27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {k : ℕ}
def Census (l k : ℕ) (V X : Type) (q : ℕ) :=
  ∃ (a b : X ↪ V) (A : Finset (X × X)) (B : Basis V a b A (dist l 1 k) ((2*l-1)^k)),
    (∀ x y, a x≠b y) ∧ A.card=q ∧ splitMask B ∧ Nonempty (Floor B (dist l 1 k)) ∧ Orders B ∧
    Blocks (allEdges B) ((2*l-1)^k*q) ∧ ∃ (Z : Type) (tag : V → Option Z), Tally tag B

theorem firstCensus (l : ℕ) (X : Type) [Fintype X] :
    Census l 0 (Bool × X) X (Fintype.card X*Fintype.card X) := by
  unfold Census
  rw [show dist l 1 0=1 by simp [dist],pow_zero,one_mul]
  have e (x y : X) : (false,x)≠(true,y) := by simp
  refine ⟨⟨fun x => (false,x),fun _ _ h => (Prod.mk.inj h).2⟩,
    ⟨fun x => (true,x),fun _ _ h => (Prod.mk.inj h).2⟩,_,complete X,e,by simp,
    exactSplit _ _ (matchDirect X),row _ e,(matchDirect X).order,starting X,_,_,unitTally _⟩

theorem nextCensus [Inhabited V] {q : ℕ} (hl : 2≤l) (p : Label F ≃ X) (s : Census l k V X q) :
    Census l (k+1) (Expanded F F (1*(2*l-1)^(k+1)) V) (Site F F) (F.modulus*F.modulus*q) := by
  obtain ⟨a,b,A,B,sep,rfl,u,⟨L⟩,o,bk,Z,tag,c⟩ := s
  let P : Unequal.Ports F F V :=
    ⟨p.toEmbedding.trans a,p.toEmbedding.trans b,fun _ _ => sep _ _⟩
  let t := 1*(2*l-1)^(k+1)
  have ht : 0<t := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have h : (2*l-1)*(dist l 1 k+2*(2*l-1)^k-dist l 1 k) ≤ 2*t := by
    unfold t;rw [pow_succ',← width]
    exact enough (by decide) (by simp)
  have hr : 0<(2*l-1)^k := Nat.pow_pos (by omega)
  have hd : 0<dist l 1 k := by unfold dist;positivity
  unfold Census
  rw [← formula]
  generalize he : 1*(2*l-1)^(k+1)=j
  rw [pow_succ']
  subst j
  refine ⟨⟨start F F t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,
    ⟨last F F t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,_,
    promote F F P p p B L le_rfl h (fun _ => rfl) (fun _ => rfl) hl ht,
    fun _ _ e => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj e)).1,number F F p p hl,
    copied F F P B p p u t,⟨nextFloor F F P p p B L le_rfl h
      (fun _ => rfl) (fun _ => rfl) hl ht⟩,
    promoteOrdered F F P p p B L (fun _ => rfl) (fun _ => rfl) hl ht le_rfl h hr hd o,
    ?_,_,_,tallyNext F F P tag p p B L (fun _ => rfl) (fun _ => rfl) hl ht le_rfl h hr hd o c⟩
  change Blocks (product F F P p p B t (fun _ => True)) _
  rw [allProduct,show (2*l-1)*(2*l-1)^k*(F.modulus*F.modulus*A.card)=
    (2*l-1)*(F.modulus*F.modulus*((2*l-1)^k*A.card)) by ring]
  exact replicate F F P bk t

end Tower
end
