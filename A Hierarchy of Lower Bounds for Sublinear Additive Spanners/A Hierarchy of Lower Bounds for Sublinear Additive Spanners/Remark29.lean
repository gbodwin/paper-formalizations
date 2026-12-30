import Midpoints29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Star
variable [Fintype V] {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)

def ground (X : Type) [Fintype X] : Floor (complete X) 1 where
  H x := if x.1 then 1 else 0
  lo _ := rfl
  hi _ := rfl
  lip _ _ _ _ := by unfold near;split_ifs <;> omega

def seed (X : Type) [Fintype X] : System (allEdges (complete X)) (ground X).H := base X

theorem tests (L : Floor B d) (S : System (allEdges B) L.H) (z : X × Y) (q : z ∈ A) :
    Walk (cross S) (left z.1) (right z.2) d ∧
      ∀ n, Walk (cross S) (left z.1) (right z.2) n → d≤n :=
  exactTests S (L.lo _) (L.hi _) (B.safe _ z q trivial)

def nextSystem [Inhabited V] (L : Floor B d) (S : System (allEdges B) L.H)
    (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
    (hl : 2≤l) (ht : 2≤t) (slack : (2*l-1)*(d+2*r-d)≤2*t) :
    System (allEdges (promote F J P p s B L le_rfl slack a b hl (by omega)))
      (nextFloor F J P p s B L le_rfl slack a b hl (by omega)).H := by
  let L' := nextFloor F J P p s B L le_rfl slack a b hl (by omega)
  have e : allEdges (promote F J P p s B L le_rfl slack a b hl (by omega)) =
      track F J P t (allEdges B) := allProduct F J P p s B t
  rw [e]
  refine combine F J P S (h:=d) ht (fun x y h => ?_)
  rw [← e] at h
  exact L'.lip _ _ _ h
end Star
end Tower
end
