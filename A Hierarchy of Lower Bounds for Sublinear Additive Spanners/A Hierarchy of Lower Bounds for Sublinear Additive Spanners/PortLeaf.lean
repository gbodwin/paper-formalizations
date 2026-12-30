import PortCopy
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

omit [Inhabited W] in
theorem occurs {G : Weighted W} {A : G.Cells K} {d c a b : ℕ}
    (f : Forward A d c a b) (g : ∃ x, a=A.tag d x) : ∃ x, b=A.tag d x := by
  induction f with
  | refl => exact g
  | step => exact ⟨_,rfl⟩
  | trans _ _ i j => exact j (i g)

theorem singleMove {c a b : ℕ} (f : Forward (bottom F) 0 c a b) :
    let x := decode (First F) a
    let y := decode (First F) b
    F.Move x.1.val x.2.val y.1.val y.2.val := by
  induction f with
  | refl => exact F.stay _ _
  | @step x y e _ _ =>
    obtain ⟨w,g,t⟩ := e
    simp only [bottom,ite_true,undo,w,t]
    exact F.step _ _ g.property
  | trans _ _ i j => exact F.join i j

def leaf (q : Request F) : Rail (firstTable F hl) q 0 l 1
    ((firstBox F hl).port false (ask F q false)) ((firstBox F hl).port true (ask F q true)) where
  entry := path F q
  exit := path F q
  phase a := (decode (First F) a).1.val
  first := Prod.ext rfl (beginRun F _ _)
  last := Prod.ext (Fin.ext (min_self _)) rfl
  same _ _ := rfl
  index _ g := by rw [show (firstBox F hl).cells.tag 0 = num by rfl, undo];exact min_eq_left g
  visited i g := ⟨i,g,rfl⟩
  cross _ g := pathEdge F q g
  localPath _ _ := .nil _
  weight x y e _ _ _ := by
    rw [show (firstBox F hl).cells.tag 0 = num by rfl,undo,undo]
    exact ⟨e.1,by have := (base F).up x y e;change 1 ≤ (base F).level y-(base F).level x;omega⟩
  rigid a f g := by
    obtain ⟨x,rfl⟩ := occurs f ⟨_,rfl⟩
    have u := singleMove F f
    have v := singleMove F g
    simp only [show (firstBox F hl).cells.tag 0 = num by rfl,undo] at u v ⊢
    obtain ⟨s,t⟩ := F.through (by omega) q.2.property (i:=x.1.val) (u:=q.1.val)
      (v:=x.2.val) u v x.2.isLt
    exact ⟨s,congrArg num (Prod.ext (Fin.ext (min_eq_left s).symm) (Fin.ext t))⟩

theorem firstChain (q : Request F) : Chain (firstData F hl).table q 1
    ((firstBox F hl).port false (ask F q false)) ((firstBox F hl).port true (ask F q true)) :=
  .leaf (leaf F hl q) ⟨fun a => Nat.le_of_lt_succ (decode (First F) a).1.isLt,rfl⟩
end Ports
end
