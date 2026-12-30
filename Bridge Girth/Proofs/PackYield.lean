import PackBlock
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

theorem transferHard (a : Tough E s d h) (b : s ⊆ t) :
    Tough (restrict E (inc t)) s d h := by
  refine ⟨a.1,?_,?_⟩
  · rintro ⟨f,i,l,k⟩
    exact a.2.1 ⟨_,_,l,fun _ _ _ x y e => k x y ⟨e,b x,b y⟩⟩
  rintro ⟨u,v,S,k⟩
  apply a.2.2
  refine ⟨u,v,S,k.left,k.right,k.cover,k.off,?_,k.small,k.less,k.cost,k.sum⟩
  exact k.across.imp
    (fun p _ _ _ x y e => p x y ⟨e,b (k.left.subset x),b (k.right.subset y)⟩)
    (fun p _ _ _ x y e => p x y ⟨e,b (k.right.subset x),b (k.left.subset y)⟩)

def rounds (h : Nat) := 1024*h*(h+1)+1
def allowance (h : Nat) := (8*h+4)*(rounds h+1)+2*rounds h

theorem packDAG (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (ph : 0<h) (cap : s.length ≤ 2^h) :
    ∃ t : Rows P V, t.Sublist s ∧ Ranked E t ∧
      s.length ≤ 2*t.length + 2*allowance h*vs.length := by
  have ok : ∀ t : Rows P V, t.Sublist s → ¬Tough E t (allowance h) h := by
    intro t a b
    exact blocked (D.subsetRows a) o (fun j => (free j).restrictTo (inc t)) ph
      (show 1024*h*(h+1)<rounds h from Nat.lt_succ_self _) (Nat.le_refl _)
      (Nat.le_trans a.length_le cap) (transferHard b (List.Subset.refl _))
  obtain ⟨t,a,c,b⟩ := extract D.nd D.col E (allowance h) h ph h cap ok
  unfold Bill at b
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at b
  refine ⟨t,a,c,?_⟩
  rw [Nat.mul_assoc 2,← Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left _ ph
  rw [Nat.mul_left_comm]
  omega

theorem packed (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (eh : EH vs.length p H) (ph : 0<h) (cap : s.length ≤ 2^h) :
    s.length ≤ 2*((H+1)*(p+ps.length)) + 2*allowance h*vs.length := by
  obtain ⟨t,a,⟨f,_,_,up⟩,b⟩ := packDAG D o free ph cap
  have dt := D.subsetRows a
  have safe := aligned dt.sys.orders o (fun j => (free j).restrictTo (inc t))
    f (fun _ _ _ e => up e.2.1 e.2.2 e.1)
  have := weighted dt o safe eh
  omega

end Bridge.Clean.Hop.Packing
