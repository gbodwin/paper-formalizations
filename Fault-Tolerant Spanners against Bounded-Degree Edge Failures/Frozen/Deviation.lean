prelude
import Frequency
namespace TraceBound
open JointCover LocalGraph WalkMix
variable {n B b d D : Nat} {f : State n}

def dev (f : State n) (u : V n → Nat) : Vec n :=
  fun x => (vol f : Int)*u x - weighted f u
def norm (f : State n) (a : Vec n) :=
  Z (vs n) fun x => (deg f x : Int)*(a x*a x)
def zeroMean (a : Vec n) : Vec n :=
  fun x => (n : Int)*a x - Z (vs n) a
def shift (a : Vec n) (c : Int) : Vec n := fun x => (n : Int)*a x - c

theorem dev_norm (f : State n) (u : V n → Nat) : (energy f u : Int) = norm f (dev f u) := by
  unfold energy weighted norm
  rw [cast]
  apply congrZ
  intro x _
  simp only [Int.natCast_mul,Nat.pow_two]
  apply congrArg
  change _ = dev f u x * dev f u x
  rw [← @Int.natAbs_mul_self (dev f u x),Int.natCast_mul]
  have he : gap (vol f*u x) (weighted f u) = (dev f u x).natAbs := by
    unfold gap dev
    rw [← Int.natCast_mul];omega
  exact congrArg (fun y : Nat => (y : Int) * y) he

theorem zero_dev (f : State n) (u : V n → Nat) :
    Z (vs n) (fun x => (deg f x : Int) * dev f u x) = 0 := by
  have h (x : V n) : (deg f x : Int)*dev f u x =
      (vol f : Int)*((deg f x : Int)*u x) - deg f x*(weighted f u : Int) := by
    unfold dev;grind
  rw [congrZ (fun x _ => h x),sub,TraceBound.left,right]
  simp only [← Int.natCast_mul,← cast]
  unfold vol weighted; exact Int.sub_self _

theorem recenter (f : State n) (u : V n → Nat) (c : Int) :
    ((n : Int)*n)*norm f (dev f u) ≤ norm f (shift (dev f u) c) := by
  let a := dev f u
  have he (x : V n) : (deg f x : Int)*(shift a c x * shift a c x) =
      (n*n : Int)*(deg f x*(a x*a x)) - (2*n*c)*(deg f x*a x) + deg f x*(c*c) := by
    unfold shift; grind
  unfold norm
  rw [congrZ (fun x _ => he x),plus,sub,TraceBound.left,TraceBound.left,show
    Z (vs n) (fun x => (deg f x : Int)*a x) = 0 from zero_dev f u,Int.mul_zero,Int.sub_zero]
  exact Int.le_add_of_nonneg_right (nn (fun x _ => Int.mul_nonneg (Int.natCast_nonneg _) (square c)))

theorem orth (a : Vec n) : Z (vs n) (zeroMean a) = 0 := by
  unfold zeroMean
  rw [sub,TraceBound.left,const,LocalGraph.size,Int.sub_self]

theorem project (a : Vec n) : dot (zeroMean a) (zeroMean a) ≤ (n*n : Int)*dot a a := by
  let c := Z (vs n) a
  have he (x : V n) : zeroMean a x * zeroMean a x =
      (n*n : Int)*(a x*a x) - (2*n*c)*a x + c*c := by
    change ((n : Int)*a x-c)*((n : Int)*a x-c) = _
    grind
  unfold dot
  rw [congrZ (fun x _ => he x),plus,sub,TraceBound.left,TraceBound.left,const,LocalGraph.size]
  have hp := Int.mul_nonneg (Int.natCast_nonneg n) (square c)
  have hh : 2*n*c*Z (vs n) a = (n : Int)*(c*c) + n*(c*c) := by unfold c;grind
  rw [hh]
  have aux (x y : Int) (h : 0 ≤ y) : x - (y+y) + y ≤ x := by omega
  exact aux _ _ hp

theorem low (r : Regular f d D) (a : Vec n) :
    (d : Int)*dot a a ≤ norm f a := by
  rw [dot,← TraceBound.left]
  exact monoZ fun x _ => Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (r.low x)) (square _)
end TraceBound
