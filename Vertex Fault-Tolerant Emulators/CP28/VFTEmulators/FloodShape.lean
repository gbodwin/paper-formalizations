import VFTEmulators.FloodRate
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

theorem homo.short (b : V) (A : Finset V) : homo (Overflow.short b A) D := by
  intro i m
  obtain ⟨j,_,k⟩ := mem_biUnion.mp m
  obtain ⟨e,_,rfl⟩ := mem_image.mp k
  exact pow_one D
theorem homo.long (b : V) (A : Finset V) : homo (Overflow.long b A) (D^2) := by
  intro i m
  obtain ⟨j,_,k⟩ := mem_biUnion.mp m
  obtain ⟨l,_,n1⟩ := mem_biUnion.mp k
  obtain ⟨e,_,rfl⟩ := mem_image.mp n1
  rfl
theorem homo.cross (i : I c) : homo (Overflow.cross i) (D^2) := by
  intro j m
  obtain ⟨_,_,k⟩ := mem_biUnion.mp m
  obtain ⟨_,_,n1⟩ := mem_biUnion.mp k
  obtain ⟨_,_,rfl⟩ := mem_image.mp n1
  rfl
theorem homo.group (j : J c) : homo (Overflow.group j) (D^2) := by
  intro i m
  obtain ⟨_,_,k⟩ := mem_biUnion.mp m
  exact homo.cross _ _ k
theorem homo.hazard (c : Spec) : homo (Overflow.hazard c) (c.d^2) := by
  intro i m
  obtain ⟨_,_,k⟩ := mem_biUnion.mp m
  simp only [mem_insert,mem_singleton] at k
  rcases k with rfl|rfl <;> rfl
theorem homo.direct (i : I c) : homo (directV i) D := by
  intro j m
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact pow_one D
theorem homo.minor (i : I c) : homo (Overflow.minor i) (D^2) :=
  fun _ m => homo.long _ _ _ (mem_filter.mp m).1

def endsX (i : Slot c) := i.1 ∈ X c ∨ i.2.1 ∈ X c
theorem flipX (i : Slot c) : endsX (revQ i) ↔ endsX i := by
  rcases i with ⟨_,_,_,_|_⟩ <;> exact or_comm
theorem sepX (i : I c) (h : ∀ j ∈ B, ¬ endsX j) : Disjoint (dirs (cross i)) (dirs B) := by
  have a : ∀ j ∈ cross i, endsX j := by
    intro j m
    obtain ⟨_,_,k⟩ := mem_biUnion.mp m
    obtain ⟨_,_,n1⟩ := mem_biUnion.mp k
    obtain ⟨_,m1,rfl⟩ := mem_image.mp n1
    exact .inr m1
  apply disjoint_left.mpr
  intro j m g
  have b : endsX j := by
    rcases mem_union.mp m with m|m
    exact a _ m
    obtain ⟨_,m1,rfl⟩ := mem_image.mp m
    exact (flipX _).mpr (a _ m1)
  rcases mem_union.mp g with m1|m1
  exact h _ m1 b
  obtain ⟨_,m2,rfl⟩ := mem_image.mp m1
  exact h _ m2 ((flipX _).mp b)

end
end VFTEmulators.Overflow
