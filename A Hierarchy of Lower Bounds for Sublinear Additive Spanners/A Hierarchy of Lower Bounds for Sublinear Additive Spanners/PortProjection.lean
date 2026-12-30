import PortLeaf
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

def node (i : Site F) : Node := ⟨i.1.val,i.2.1.val,i.2.2.val⟩
def unpack (a : ℕ) := decode (Site F) a.unpair.1
theorem retrieve (i : Site F) : unpack F (name F i) = i := by simp [unpack,name,undo]

omit [NeZero F.modulus] in
theorem nodeInj : Function.Injective (node F) := fun _ _ e =>
  Prod.ext (Fin.ext (congrArg Node.row e))
    (Prod.ext (Fin.ext (congrArg Node.left e)) (Fin.ext (congrArg Node.right e)))

omit [NeZero F.modulus] [Inhabited W] in
theorem matchNode (q : Next F Q) {i : ℕ} (h : i ≤ 2*l) :
    node F (walk F π R.ask q i) =
      point F F q.1.1.val q.1.2.val (lab F π R.ask q false).val.val (lab F π R.ask q true).val.val i :=
  by simp only [node,walk,min_eq_left h];rfl

omit [NeZero F.modulus] in
theorem arcNode {i j : Site F} {a : P} (e : (layout F π).arc i j a) :
    Modular21.Edge F F (node F i) (node F j) := by
  have g := e.2
  refine ⟨e.1,?_⟩
  by_cases h : i.1.val%2=0
  · rw [ite_eq_left (show (node F i).row%2=0 from h)]
    rw [show side i.1.val=false by simp [side,h]] at g
    exact ⟨⟨_,(π.symm a).property,congrArg (fun p : Start F => p.1.val) g⟩,
      by have z := congrArg (fun p : Start F => p.2.val) g;exact z⟩
  rw [ite_eq_right (show ¬(node F i).row%2=0 from h)]
  rw [show side i.1.val=true by simp [side,show i.1.val%2=1 by omega]] at g
  exact ⟨⟨_,(π.symm a).property,congrArg (fun p : Start F => p.2.val) g⟩,
    by have z := congrArg (fun p : Start F => p.1.val) g;exact z⟩

include R in
theorem project {c a b : ℕ} (f : Forward (nextBox F π B hl).cells K c a b) :
    Projection F F (node F (unpack F a)) (node F (unpack F b)) := by
  induction f with
  | refl => exact reflexive _ _ _
  | step e _ _ =>
    rw [tagK R,tagK R,retrieve,retrieve]
    rcases (layout F π).classify B e with t|⟨i,j,u,g,rfl,rfl⟩
    · rw [t.1];exact reflexive _ _ _
    exact forward F F (arcNode F π g)
  | trans _ _ i j => exact Modular21.trans F F i j

theorem rigid (q : Next F Q) {c a : ℕ}
    (f : Forward (nextBox F π B hl).cells K c (name F (walk F π R.ask q 0)) a)
    (g : Forward (nextBox F π B hl).cells K c a (name F (walk F π R.ask q (2*l)))) :
    (unpack F a).1.val ≤ 2*l ∧ a = name F (walk F π R.ask q (unpack F a).1.val) := by
  have p := project R F hl π f
  have w := project R F hl π g
  rw [retrieve,matchNode R F π q (Nat.zero_le _)] at p
  rw [retrieve,matchNode R F π q le_rfl] at w
  obtain ⟨h,k⟩ := Modular21.unique F F (by omega)
    (lab F π R.ask q false).property (lab F π R.ask q true).property q.1.1.isLt q.1.2.isLt
    (u:=node F (unpack F a)) (unpack F a).2.1.isLt (unpack F a).2.2.isLt p w
  have r := nodeInj F (k.trans (matchNode R F π q h).symm)
  have s : ∃ x, name F (walk F π R.ask q 0) = (nextBox F π B hl).cells.tag K x :=
    ⟨(layout F π).put (walk F π R.ask q 0) default,by rw [tagK R];rfl⟩
  refine ⟨h,?_⟩
  have t : name F (unpack F a)=a := by
    obtain ⟨x,u⟩ := occurs f s
    rw [u,tagK R,retrieve]
  exact t.symm.trans (congrArg (name F) r)
end Ports
end
