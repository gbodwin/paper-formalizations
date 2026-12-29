prelude
import Deviation
namespace TraceBound
open JointCover LocalGraph WalkMix
variable {n B b d D : Nat} {f : State n}

theorem select (l : List (V n)) (h : l.Nodup) (u : Vec n) :
    Z (vs n) (fun y => if y ∈ l then u y else 0) = Z l u := by
  let t := fun y z => if z = y then u y else 0
  have eq (y : V n) : (if y ∈ l then u y else 0) = Z l (t y) := by
    have e (z : V n) : t y z = (hit y z : Int)*u y := by
      by_cases he : z = y <;> simp [t,hit,he]
    rw [congrZ (fun z _ => e z),right,← cast]
    by_cases hy : y ∈ l
    · have he : mass l (hit y) = 1 := Nat.le_antisymm (Fabric.oneHit h _)
        (by simpa [hit] using summand hy (hit y))
      simp [hy,he]
    · simp [hy,Host.no_hit hy]
  rw [congrZ (fun y _ => eq y),swap]
  exact congrZ fun z _ => diagonal u z

theorem row (b : Nat) (f : State n) (u : Vec n) (x : V n) :
    mv (centered b f) (zeroMean u) x = b * Z (adj f x) (zeroMean u) := by
  let v := zeroMean u
  have e (y : V n) : centered b f x y * v y =
      b*(if y ∈ adj f x then v y else 0) - v y := by
    have he : (key x y).1 ≠ (key x y).2 ↔ y ≠ x := by
      rcases orient x y with hh|hh <;> rw [hh] <;> simp [eq_comm]
    simp only [centered,entry,he,neighbors]
    split <;> grind
  rw [mv,dot,congrZ (fun y _ => e y),sub,TraceBound.left,
    select (adj f x) ((row_nd x).filter _),show Z (vs n) v = 0 from orth u,Int.sub_zero]

def image (f : State n) (B : Nat) (u : V n → Nat) :=
  shift (dev f (act f B u)) (B*Z (vs n) (dev f u))

theorem transform (s : Scale f B) (u : V n → Nat) (x : V n) :
    B * mv (centered b f) (zeroMean (dev f u)) x =
      (b : Int)*deg f x*image f B u x := by
  rw [row]
  have hw : (deg f x : Int)*act f B u x = B*Z (adj f x) (fun y => ↑(u y)) := by
    rw [← cast,act,← Int.natCast_mul,clear_den s,Int.natCast_mul]
  have hy : (weighted f (act f B u) : Int) = B*(weighted f u : Int) := by
    rw [invariant s,Int.natCast_mul]
  have eq : Z (adj f x) (zeroMean (dev f u)) =
      (n : Int)*((vol f : Int)*Z (adj f x) (fun y => ↑(u y)) - deg f x*(weighted f u : Int)) -
        deg f x*Z (vs n) (dev f u) := by
    unfold zeroMean
    rw [sub,TraceBound.left,const]
    have aux : Z (adj f x) (dev f u) =
        (vol f : Int)*Z (adj f x) (fun y => ↑(u y)) - deg f x*(weighted f u : Int) := by
      unfold dev
      rw [sub,TraceBound.left,const];rfl
    rw [aux];rfl
  rw [eq,image,shift,show dev f (act f B u) x =
    (vol f : Int)*act f B u x - weighted f (act f B u) by rfl,hy]
  grind
end TraceBound
