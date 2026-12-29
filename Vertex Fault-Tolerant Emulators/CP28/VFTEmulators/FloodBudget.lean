import VFTEmulators.FloodLights
import VFTEmulators.FloodConflict
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {hd : 0 < c.d} {p q r : ℕ} {P Q : Bag c → Prop}
local notation "N" => Fintype.card (Tape c)
open Gadget (depth cutCount)
variable {B C : Bag c} {n w₀ : ℕ}

def regular (R : Bag c) := (∀ i ∈ Reject.shortWords (X c) z v ∪ Reject.longWords (X c) (Y c) z v,
    i ∉ R) → Calm R
def score (c : Spec) :=
  c.d*4+c.d*4+c.d*(c.q*4)+4+c.p*2+c.g*c.h*2+c.g*c.h*2+
    (128*c.f^3*c.d+(4*(32*c.f^2*c.d)+(4*(2*(c.h*c.m+4*c.f^2)*c.d+32*c.f^2*c.d)+
    c.d*(64*c.f^4))))

theorem totalScore (o : Room c) : 8192*score c ≤ D^2 := by
  have hq : c.q ≤ ff := Nat.le_add_left ..
  have b := Nat.mul_le_mul_left D hq
  have r1 := Nat.mul_le_mul_right D (roomy o)
  have r2 := Nat.mul_le_mul_right D (space o (by decide : 2 < 20))
  have r3 := Nat.mul_le_mul_right D (space o (by decide : 3 < 20))
  have r4 := Nat.mul_le_mul_right D (space o (by decide : 4 < 20))
  have r5 := Nat.mul_le_mul_right D o.group
  have gt : 2^40*D ≤ D^2 := by
    rw [pow_two]
    apply Nat.mul_le_mul_right
    have := roomy o;have := huge o;omega
  have z1 : 4+c.p*2+c.g*c.h*2+c.g*c.h*2 ≤ D := by
    have := o.ag;have := o.fval;have := roomy o;have := huge o;omega
  unfold score
  linarith only [z1,gt,r1,r2,r3,r4,r5,b,Nat.zero_le (D^2)]

theorem cost (hd : 0 < D) (o : Room c) : risk hd (score c) regular := by
  have a := risk.first hd o
  have b := (risk.miss hd (homo.hazard c) (mul_one _)).relax
    (show 2*(hazard c).card*1 ≤ 128*ff^3*D by linarith only [hazardDeck o])
  have e := risk.quarter (A := fun i R => cleanX R i) (risk.cleanLeft hd o)
  have f1 := risk.quarter (A := fun i R => cleanY R i) (risk.cleanRight hd o)
  have k := risk.all (risk.avoidY hd o)
  simp only [I,Fintype.card_prod,Fintype.card_fin] at k
  apply (a.both (b.both (e.both (f1.both k)))).map
  rintro R ⟨⟨a1,a2,a3,a4,a5,a6,a7⟩,b1,e1,f2,k1⟩ off
  exact ⟨a1,a2,a3,a4,a5,a6,a7,b1,e1,f2,k1,off⟩

theorem smallFail (hd : 0 < D) (o : Room c) : 8192*(fail hd regular).card ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hd)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left 8192 (cost hd o)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (totalScore o)

theorem failure (hd : 0 < D) (o : Room c) :
    N ≤ 8192 * cutCount (fun t1 : Tape c => ∀ τ ≤ c.p*c.h,
      Reject.exceeds (scanView (Length.full hd t1)) u v D τ) := by
  apply Reject.joint hd rank (posD o) (by simp [X] : (v : V) ∉ X c)
    (by simp : (z : V) ≠ v) (xsz c) (ysz c)
    (fun t1 => actualSpan (Length.full hd t1)) (fun t1 => scanView (Length.full hd t1))
    (fail hd regular) (smallFail hd o) (W:=Ws c) (A:=Ai)
  intro t1 m h
  have e : regular (draw hd t1) := by
    by_contra a
    exact m (mem_filter.mpr ⟨mem_univ _,a⟩)
  exact scanBlocks _ o (e (fun i mi => mt (memDraw t1 i).mp (h i mi)))

end
end VFTEmulators.Overflow
