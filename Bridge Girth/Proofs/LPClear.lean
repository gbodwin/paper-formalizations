import LPOptimum
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

theorem positive (q : Q a) (pos : 0≤a) : ∃ i j : Nat, 0<j ∧ a*(j:R)=(i:R) := by
  obtain ⟨i,j,h,e⟩ := q
  have posj : (0:R)<((j*j:Int) : R) := by
    rcases LinearOrder.trichotomy 0 (j:R) with p|z|n
    · have := mul_pos p p
      grind
    · exact False.elim (h z.symm)
    have := mul_pos (show 0< -(j:R) by grind) (show 0< -(j:R) by grind)
    grind
  have eq : a * ((j*j:Int):R) = ((i*j:Int):R) := by grind
  have m : 0<j*j := by
    apply Classical.byContradiction
    intro no
    have := nonpos_intCast_of_nonpos (R:=R) _ (show j*j≤0 by omega)
    grind
  have s : 0≤i*j := by
    apply Classical.byContradiction
    intro no
    have := neg_intCast_of_neg (R:=R) _ (show i*j<0 by omega)
    have := mul_nonneg pos (Preorder.le_of_lt posj)
    grind
  refine ⟨(i*j).toNat,(j*j).toNat,by omega,?_⟩
  have zj : ((j*j).toNat:Int) = j*j := by omega
  have zi : ((i*j).toNat:Int) = i*j := by omega
  rw [← zj,← zi] at eq
  simpa only [Ring.intCast_natCast] using eq

theorem clearAll (q : ∀ y∈xs, Q (u y)) (pos : ∀ y∈xs, 0≤u y) :
    ∃ (b : Nat) (w : X → Nat), 0<b ∧ ∀ i∈xs, u i*(b:R)=(w i:R) := by
  induction xs with
  | nil => exact ⟨1,fun _ => 0,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,w,p,h⟩ := ih (fun _ m => q _ (.tail _ m)) (fun _ m => pos _ (.tail _ m))
    obtain ⟨i,j,r,e⟩ := positive (q _ (.head _)) (pos _ (.head _))
    refine ⟨b*j,fun y => if y=x then b*i else w y*j,Nat.mul_pos p r,?_⟩
    intro y m
    by_cases l : y=x
    · subst y
      grind
    have := h _ ((List.mem_cons.mp m).resolve_left l)
    simp only [ite_eq_right l]
    grind
end Bridge.Clean.LP
