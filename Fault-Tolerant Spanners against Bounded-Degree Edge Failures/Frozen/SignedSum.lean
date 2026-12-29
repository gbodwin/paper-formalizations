prelude
import JointWalk
import Init.GrindInstances
import Init.Grind
namespace TraceBound
open JointCover LocalGraph
variable {X Y : Type}

def Z (l : List X) (f : X → Int) := (l.map f).sum
@[simp] theorem nil (f : X → Int) : Z [] f = 0 := rfl
@[simp] theorem cons (x : X) (l : List X) (f : X → Int) : Z (x::l) f = f x + Z l f := by
  simp [Z]

theorem congrZ {l : List X} {f g : X → Int} (h : ∀ x ∈ l, f x = g x) : Z l f = Z l g :=
  congrArg List.sum (List.map_congr_left h)
theorem monoZ {l : List X} {f g : X → Int} (h : ∀ x ∈ l, f x ≤ g x) : Z l f ≤ Z l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [cons,cons]
    exact Int.add_le_add (h _ (.head _)) (ih (fun y hy => h y (.tail _ hy)))
theorem cast (l : List X) (f : X → Nat) : (mass l f : Int) = Z l (fun x => ↑(f x)) := by
  induction l <;> simp_all
theorem const (l : List X) (c : Int) : Z l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [cons,ih,List.length_cons]; simp; grind
theorem plus (l : List X) (f g : X → Int) :
    Z l (fun x => f x + g x) = Z l f + Z l g := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [cons,cons,cons,ih]; omega
theorem sub (l : List X) (f g : X → Int) :
    Z l (fun x => f x - g x) = Z l f - Z l g := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [cons,cons,cons,ih]; omega
theorem left (l : List X) (c : Int) (f : X → Int) :
    Z l (fun x => c * f x) = c * Z l f := by
  induction l <;> simp_all [Int.mul_add]
theorem right (l : List X) (f : X → Int) (c : Int) :
    Z l (fun x => f x * c) = Z l f * c := by
  induction l <;> simp_all [Int.add_mul]
theorem swap (l : List X) (r : List Y) (f : X → Y → Int) :
    Z l (fun x => Z r (f x)) = Z r (fun y => Z l (fun x => f x y)) := by
  induction l with
  | nil => simp [const]
  | cons _ _ ih => simp only [cons,ih,plus]
theorem triangle (l : List X) (f : X → Int) :
    (Z l f).natAbs ≤ mass l (fun x => (f x).natAbs) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [cons,mcons]; exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
theorem square (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self];omega
theorem nn {l : List X} {f : X → Int} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ Z l f := by
  simpa only [const,Int.mul_zero] using monoZ h
theorem scale (c x : Int) : c*(x*x) = c*x*x := by grind
end TraceBound
