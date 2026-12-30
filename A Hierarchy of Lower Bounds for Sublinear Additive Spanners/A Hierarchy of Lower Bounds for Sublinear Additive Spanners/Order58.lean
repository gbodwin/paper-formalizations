import Lift58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)

abbrev allEdges := B.mask (fun _ => True)

def Orders : Prop :=
  ∀ z ∈ A, Rigid (allEdges B) (left z.1) (right z.2) d

abbrev Keys (X Y V : Type) := X × Y → V → V → Prop

structure Matches (K : Keys X Y V) : Prop where
  order : Orders B
  swap : ∀ z u v, K z u v → K z v u
  valid : ∀ z u v, K z u v → z ∈ A
  occurs : ∀ z u v, K z u v → Uses (allEdges B) (left z.1) (right z.2) d u v
  cuts : ∀ f u v, B.mask f u v ↔ allEdges B u v ∧ ∀ z, K z u v → f z

theorem allProduct (t : ℕ) : product F J P p s B t (fun _ => True) =
    track F J P t (allEdges B) := by
  have g : inner F J p s B (fun _ => True)=fun _ _ => allEdges B := by
    funext i x
    have h : gate F J p s (fun _ => True) i x=fun _ => True := by
      funext y;exact propext ⟨fun _ => trivial,fun _ _ _ _ => trivial⟩
    rw [inner,h]
  rw [product,g]

variable [Inhabited V] (L : Floor B h)
  (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
  (hl : 2≤l) (ht : 0<t) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)
  (hr : 0<r) (hd : 0<d)

include L a b hl ht lo slack hr hd in
theorem install (q : Query F J) (m : child F J p s q ∈ A) :
    Setup F J P t h d (allEdges B) q := by
  refine ⟨hl,ht,hd,?_,B.sym _,⟨L.H,fun x => by rw [a,L.lo],fun y => by rw [b,L.hi],L.lip _⟩,?_,?_,?_⟩
  · have eq : (2*l-1)*(d+2*r-h)+(2*l-1)*h=(2*l-1)*d+(2*l-1)*(2*r) := by
      rw [← mul_add,Nat.sub_add_cancel (by omega),mul_add]
    have k : 0<(2*l-1)*(2*r) := Nat.mul_pos (by omega) (by omega)
    unfold cost;omega
  · rw [a,b]
    intro n w
    simpa using B.gap (fun _ => True) _ m n w
  · rw [a,b];exact B.safe _ _ m trivial
  intro n w
  rw [← allProduct F J P p s B t] at w
  simpa using detour F J P p s B L a b hl ht lo slack (fun _ => True) q m w

include L a b hl ht lo slack hr hd in
theorem promoteOrdered (o : Orders B) :
    Orders (promote F J P p s B L lo slack a b hl ht) := by
  intro z m
  obtain ⟨q,rfl,g⟩ := selected F J p s m
  have e : Rigid (allEdges B) (P.left q.a) (P.right q.b) d := by rw [a,b];exact o _ g
  change Rigid (product F J P p s B t (fun _ => True)) _ _ _
  rw [allProduct]
  exact rigidStep F J P (install F J P p s B L a b hl ht lo slack hr hd q g) e

end Tower
end
