import VFTEmulators.FloodShape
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

theorem stemSize (i : I c) : (stem i).card ≤ ff := by
  apply (card_union_le ..).trans
  rw [aysz,tysz];exact le_rfl
theorem tSize (i : I c) (l : L c) : (near (t i l)).card = 2 := by simp [near]
theorem xSize (i : I c) : (near (x i)).card ≤ c.p+2 := by
  apply (card_union_le ..).trans
  simp
variable (o : Room c)
include o
theorem xDeck (i : I c) : (short (x i) (near (x i))).card ≤ 2*c.p*D := by
  have h : ∀ j ∈ near (x i), (near j).card ≤ D+ff := by
    intro j m
    simp [near,Ws] at m
    rcases m with rfl|rfl|⟨k,rfl⟩
    rotate_left 2
    · apply (card_union_le ..).trans
      rw [xsz,asz];have := o.fval;have := o.ag;omega
    all_goals apply (card_insert_le ..).trans;rw [xsz];have := huge o;omega
  apply ((shortBound _ _ h).trans (Nat.mul_le_mul_right _ (xSize i))).trans
  have a : 2*(c.p+2) ≤ 3*c.p := by have := o.large;omega
  have b : 3*(D+ff) ≤ 4*D := by have := roomy o;omega
  nlinarith only [Nat.mul_le_mul_right (D+ff) a,Nat.mul_le_mul_left c.p b]

theorem yDeck (i : I c) : (short (y i) (stem i)).card ≤ c.h*c.m+4*ff^2 := by
  have ha : ∀ j ∈ Ay i, (near j).card ≤ c.m+c.p+1 := by
    intro j m
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    apply (card_union_le ..).trans
    rw [card_singleton]
    apply Nat.add_le_add_right
    apply (card_union_le ..).trans
    rw [yasz,wsz]
  have ht : ∀ j ∈ Ty i, (near j).card ≤ 2 := by
    intro j m
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    exact (tSize ..).le
  have h1 := shortBound (y i) _ ha
  have h2 := shortBound (y i) _ ht
  rw [aysz] at h1;rw [tysz] at h2
  rw [short,stem,union_biUnion]
  apply ((card_union_le ..).trans (Nat.add_le_add h1 h2)).trans
  have hh : c.h ≤ ff := Nat.le_add_right ..
  have hq : c.q ≤ ff := Nat.le_add_left ..
  have hp : c.p+1 ≤ 2*ff := by have := o.large;have := o.fval;omega
  nlinarith only [Nat.mul_le_mul hh hp,hq,huge o]
theorem longDeck {B : Finset V} (b : V) (h : B.card ≤ 2*ff) :
    (long b B).card ≤ 16*ff^2*D := by
  exact ((longBound o b B).trans (Nat.mul_le_mul_right _ h)).trans_eq (by ring)
theorem hazardDeck : (hazard c).card ≤ 64*ff^3*D := by
  have a : (active c).card ≤ 4*D := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (card_union_le ..) (hubSize o)).trans
    rw [xsz,ysz];have := roomy o;omega
  unfold hazard
  apply (bi _ _ (n:=2) (fun _ _ => (card_insert_le ..).trans (by simp))).trans
  rw [card_product,card_product,card_product]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hubSize o)
    (Nat.mul_le_mul (hubSize o) (Nat.mul_le_mul (hubSize o) a)))).trans_eq (by ring)

end
end VFTEmulators.Overflow
