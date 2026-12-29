import VFTEmulators.FloodBase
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

def homo (B : Bag c) (n : ℕ) := ∀ i ∈ B, D^(depth i).val = n
theorem revInv : Function.Involutive (@revQ c) := by rintro ⟨_,_,_,_|_⟩ <;> rfl
theorem homo.rev (h : homo B n) : homo (B.image revQ) n := by
  intro i m
  obtain ⟨⟨a,b,j,_|k⟩,h1,rfl⟩ := mem_image.mp m <;> have aux := h _ h1 <;> exact aux
def dirs (B : Bag c) := B ∪ B.image revQ
theorem homo.dirs' (h : homo B n) : homo (dirs B) n := by
  intro i m;rcases mem_union.mp m with m|m
  exact h i m
  exact h.rev i m
theorem dirSize (B : Bag c) : (dirs B).card ≤ 2*B.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
theorem openedDir {R : Bag c} (h : 0 < count R B) : ∃ i ∈ dirs B, i ∈ R := by
  obtain ⟨j,a⟩ := card_pos.mp h
  obtain ⟨m,o⟩ := mem_filter.mp a
  rcases o with o|o
  exact ⟨_,mem_union_left _ m,o⟩
  exact ⟨_,mem_union_right _ (mem_image_of_mem _ m),o⟩

theorem memDraw (t1 : Tape c) (i : Slot c) : i ∈ draw hd t1 ↔ Reject.actual hd rank t1 i := by
  simp [draw,draws,Reject.actual]
theorem singleCount (hd : 0 < D) (i : Slot c) :
    D^(depth i).val * cutCount (fun t1 => Reject.actual hd rank t1 i) = N := by
  simpa [cutCount] using Reject.slice hd rank i (fun _ => True) (by intros;rfl)
theorem risk.miss (hd : 0 < D) (h : homo B n) (w : n*w₀ = D^2) :
    risk hd (2*B.card*w₀) (fun R => count R B = 0) := by
  have s : ∀ i ∈ dirs B, risk hd w₀ (fun R => i ∉ R) := by
    intro i m
    have a := singleCount hd i
    rw [h.dirs' i m] at a
    have e : (fail hd (fun R => i ∉ R)).card = cutCount (fun t1 => Reject.actual hd rank t1 i) := by
      simp [fail,cutCount,memDraw]
    unfold risk;rw [e,← w,mul_comm n,mul_assoc,a]
  apply ((risk.each _ s).relax (Nat.mul_le_mul_right _ (dirSize _))).map
  intro R e
  by_contra! a
  obtain ⟨i,m,r1⟩ := openedDir (Nat.pos_of_ne_zero a)
  exact e i m r1

end
end VFTEmulators.Overflow
