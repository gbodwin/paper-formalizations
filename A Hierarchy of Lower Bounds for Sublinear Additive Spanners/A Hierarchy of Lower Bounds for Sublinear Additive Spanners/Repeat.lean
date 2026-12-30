import Amplify
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y)
  (B : Basis V left right A d r)

variable [Inhabited V]

def nextFloor (L : Floor B h) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)
    (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
    (hl : 2≤l) (ht : 0<t) : Floor (promote F J P p s B L lo slack a b hl ht) (cost l t h) where
  H := fill F J P (fun i _ => layer l t h i L.H) t
  lo x := by
    change layer l t h 0 L.H default=0
    simp [layer]
  hi y := by
    change layer l t h (2*l) L.H default=_
    simp [layer,cost]
  lip f u v e := by
    let val : ℕ → Site F J → V → ℕ := fun i _ => layer l t h i L.H
    have ext (i) (z : i=0 ∨ i=2*l) (x) (u v : V) : val i x u=val i x v := by
      simp [val,layer,show ¬(0 < i ∧ i<2*l) by omega]
    have g : Room F J P val t := by
      intro i hi x y c k
      have m := bridge F J P (t:=t) L.H (h:=h)
        (fun z => by rw [a,L.lo]) (fun z => by rw [b,L.hi]) hi k
      unfold val
      omega
    have loc (i) (z : 0 < i) (w : i<2*l) (x) (u v : V) (k : inner F J p s B f i x u v) :
        near (val i x u) (val i x v) := layers z w (L.lip _ _ _ k)
    change graph F J P t (inner F J p s B f) u v at e
    exact ⟨gradient F J P val ext g ht loc e.symm,gradient F J P val ext g ht loc e⟩

def width (l γ r : ℕ) := γ*((2*l-1)*r)

theorem enough (hg : 0<γ) (gap : d-h ≤ (γ-1)*r) :
    (2*l-1)*(d+2*r-h) ≤ 2*width l γ r := by
  have z : (γ-1)*r+r=γ*r := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hg]
  have j : r ≤ γ*r := Nat.le_mul_of_pos_left r hg
  calc
    _ ≤ (2*l-1)*(2*(γ*r)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold width;ring

theorem continueGap (hd : h≤d) (gap : d-h ≤ (γ-1)*r) :
    cost l t h ≤ cost l t d ∧
    cost l t d - cost l t h ≤ (γ-1)*((2*l-1)*r) := by
  unfold cost
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _,?_⟩
  rw [Nat.add_sub_add_left,← Nat.mul_sub]
  exact (Nat.mul_le_mul_left _ gap).trans_eq (by ring)
end Tower
end
