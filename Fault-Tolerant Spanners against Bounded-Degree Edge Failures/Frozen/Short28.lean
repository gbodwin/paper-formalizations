prelude
import Passage28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

theorem scarce (u : WeightedUnit (fun _ => W) D) (r : Bool) :
    mass D (fun a => mark (if r then a.2 else a.1)) ≤ 14*b*W := by
  apply Nat.le_trans (m:=mass D (fun a => mass (inner b L) (fun x => loadSide x r a)))
  · apply mono
    intro a _
    let v := if r then a.2 else a.1
    by_cases m : v ∈ inner b L
    · have z := summand m (fun x => loadSide x r a)
      unfold v at m z
      simpa [mark,m,loadSide,hit] using z
    · unfold v at m;simp [mark,m]
  rw [swapMass]
  apply Nat.le_trans (mono (z:=fun _ => W) (fun x _ => u r x))
  rw [mconst,countInner];exact Nat.le_refl _

theorem estimate {T F : Nat} (bpos : 0<b) (h : W*2696 ≤ b)
    (z : F*b ≤ (T*(W+W)+T*(W+W)+(14*b*W+14*b*W)*(24*(T*2/b)))*2) :
    F ≤ T := by
  have e : (14*b*W+14*b*W)*(24*(T*2/b)) ≤ 1344*(T*W) := by
    rw [← Nat.two_mul,show 1344=2*14*24*2 by decide]
    calc
      _ = 2*14*24*(b*(T*2/b))*W := by ac_rfl
      _ ≤ 2*14*24*(T*2)*W := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
      _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_right _ bpos
  apply Nat.le_trans z
  have t := Nat.mul_le_mul_left T h
  rw [←Nat.mul_assoc] at t
  rw [Nat.mul_add]
  omega

theorem short {s : Nat} (p : 0<b) (wide : 52 ≤ s*12) (h : W*2696 ≤ b) (pb : 1 ≤ B) :
    Expansion (@graph b L) (WeightedUnit (fun _ => W)) 12 s 1 B := by
  intro D u localD G cov w wc
  have e : mass D (fun a => sep graph w (s*12) a * (s*12)*b) ≤
      mass D (fun a => (toll G w a.1+toll G w a.2+
        (mark a.1+mark a.2)*(24*(mass G w*2/b)))*2) :=
    mono (fun a m => ticket p cov wc wide (localD a m))
  rw [mscale,mscale,mscale,mplus,mplus,mscale,mplus] at e
  have f : mass D (fun a => toll G w a.1) ≤ mass G w*(W+W) :=
    endpointBound u false
  have g : mass D (fun a => toll G w a.2) ≤ mass G w*(W+W) :=
    endpointBound u true
  rw [Nat.mul_one]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ pb)
  apply estimate p h
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add f g)
    (Nat.mul_le_mul_right _ (Nat.add_le_add (scarce u false) (scarce u true)))))
end Corridor
