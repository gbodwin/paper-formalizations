import FixedStretch.PatchPrice
namespace FixedStretch.Transfer
open Grouping

def size (n : ℕ) := n.sqrt+1
def level (n c r : ℕ) := 8 + size n/(c*(r*r))

theorem lower_level (n c r : ℕ) (hc : 0 < c) (hr : 0 < r) :
    size n ≤ c*(r*(r*level n c r)) := by
  have h := Nat.lt_mul_div_succ (size n) (show 0 < c*(r*r) by positivity)
  exact h.le.trans ((Nat.mul_le_mul_left _ (show size n/(c*(r*r))+1 ≤ level n c r by
    unfold level;omega)).trans_eq (by ring))

theorem upper_level (n c u m : ℕ) (hn : 0 < n) (hu : 0 < u)
    (hs : (8*c)^3 ≤ size n) (h : 1024*u^10*grid n ≤ m) (hm : m ≤ n^2) :
    let r := u^12
    let B := level n c r
    (r*(r*(r*(c*B))))*n^4 ≤ m^3 := by
  let s := size n
  let r := u^12
  have hx : u^10*s ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = u^10*grid n := by unfold s size grid;ring
      _ ≤ 1024*u^10*grid n := by gcongr;omega
      _ ≤ n*n := h.trans (hm.trans_eq (sq _))
  have hs' : n ≤ s^2 := by simpa [s,size,sq] using (Nat.lt_succ_sqrt n).le
  have hp : u^10 ≤ s := Nat.le_of_mul_le_mul_right
    (hx.trans (hs'.trans_eq (sq _))) (by unfold s size;omega)
  have ha : 8*c*u^6 ≤ s := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    have ht : u^(10*2) ≤ s^2 := by rw [pow_mul]; exact Nat.pow_le_pow_left hp 2
    exact (Nat.mul_le_mul hs ((Nat.pow_le_pow_right hu (by decide : 6*3 ≤ 10*2)).trans
      ht)).trans_eq (by unfold s; ring)
  have hb : r*(r*(r*(c*level n c r))) ≤ 2*u^30*s := by
    have he := Nat.mul_div_le s (c*(r*r))
    calc
      _ = (8*c*u^6)*u^30 + r*(c*(r*r)*(s/(c*(r*r)))) := by
        unfold level r s; ring
      _ ≤ s*u^30 + u^30*s := Nat.add_le_add (Nat.mul_le_mul_right _ ha)
          (Nat.mul_le_mul (Nat.pow_le_pow_right hu (by decide)) he)
      _ = _ := by ring
  change r*(r*(r*(c*level n c r)))*n^4 ≤ m^3
  calc
    _ ≤ 2*u^30*s*n^4 := Nat.mul_le_mul_right _ hb
    _ = 2*u^30*s*n^3*n := by ring
    _ ≤ 1024^3*u^30*s*n^3*s^2 := by gcongr; norm_num
    _ = (1024*u^10*grid n)^3 := by unfold grid s size;ring
    _ ≤ m^3 := Nat.pow_le_pow_left h _

theorem scale_ok (n u m : ℕ) (hn : 0 < n) (hu : 0 < u)
    (h : 1024*u^10*grid n ≤ m) (hm : m ≤ n^2) :
    512*n^3*u^20 ≤ m^2 ∧ 2*u^12 ≤ m ∧ 1024*grid n ≤ m := by
  have h₁ : 512*n^3*u^20 ≤ m^2 := by
    calc
      _ ≤ 1024^2*(grid n)^2*u^20 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (grid_size hn).1)
      _ = (1024*u^10*grid n)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left h _
  have h₂ : 512*u^20 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
    exact (le_of_eq (by ring : n^3*(512*u^20)=512*n^3*u^20)).trans
      (h₁.trans ((Nat.pow_le_pow_left hm 2).trans_eq (by ring)))
  have h₃ : 1024*grid n ≤ m := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
    (show 0 < u^10 by positivity))).trans h
  exact ⟨h₁, ((Nat.mul_le_mul (by decide : 2 ≤ 512) (Nat.pow_le_pow_right hu
      (by decide : 12 ≤ 20))).trans h₂).trans ((Nat.le_mul_of_pos_right _
        (Nat.succ_pos n.sqrt)).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans h₃)),h₃⟩

theorem tall (h u : ℕ) (hu : 1+128*setup ≤ u) (hl : h^4 < u^5) :
    peak (u^12) (coeff (h^4)) ≤ u^20 := by
  have h₁ : 0 < u := by omega
  unfold peak coeff
  calc
    _ ≤ 1+2*(u^12*(32*setup*u^5)) := by gcongr;omega
    _ = 1 + (64*setup)*u^17 := by ring
    _ ≤ u*u^17 := by
      have hp : 1 ≤ u^17 := Nat.pow_pos h₁
      nlinarith only [Nat.mul_le_mul_right (u^17) hu,hp,Nat.zero_le (setup*u^17)]
    _ = u^18 := by ring
    _ ≤ _ := Nat.pow_le_pow_right h₁ (by decide)
end FixedStretch.Transfer
