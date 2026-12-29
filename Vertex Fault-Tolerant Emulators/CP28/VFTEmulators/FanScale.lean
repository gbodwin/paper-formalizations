import VFTEmulators.FanPrefix
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def pad (s : ℕ) := s^126 / 3 - (3*s^40 + 6)
theorem space {s : ℕ} (hs : 65 ≤ s) : 2*(s^5+1)^5 < s^40 := by
  have h : 1 ≤ s := by omega
  have g : 1 ≤ s^5 := Nat.one_le_pow _ _ h
  have l : 64 < s^15 := by
    apply lt_of_lt_of_le (show 64 < s^1 by rw [pow_one];omega)
    exact Nat.pow_le_pow_right h (by decide)
  calc
    _ ≤ 2*(2*s^5)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 64*s^25 := by ring
    _ < s^15*s^25 := Nat.mul_lt_mul_of_pos_right l (by positivity)
    _ = _ := by ring
theorem tuned {s : ℕ} (hs : 65 ≤ s) (dvd : 3 ∣ s) :
    (s^42)^3 = 3 * Fintype.card (N (s^40) (pad s)) := by
  have h : 1 ≤ s := by omega
  have g : 1 ≤ s^40 := Nat.one_le_pow _ _ h
  have l : 65 ≤ s^86 := hs.trans (by
    simpa using Nat.pow_le_pow_right h (show 1 ≤ 86 by decide))
  have t : 65*s^40 ≤ s^126 := (Nat.mul_le_mul_right _ l).trans_eq (by ring)
  have d : 3 ∣ s^126 := dvd_pow dvd (by decide)
  rw [size,pad,show (s^42)^3 = s^126 by ring]
  omega
theorem capacity {s : ℕ} (hs : 65 ≤ s) : 3*s^40 + 6 < 96*s^42 := by
  have h : 1 ≤ s := by omega
  have g : 1 ≤ s^40 := Nat.one_le_pow _ _ h
  have l := Nat.pow_le_pow_right h (show 40 ≤ 42 by decide)
  omega
theorem actualSlots {s : ℕ} (q : Coin (N m p)) :
    slots s q * (if q.2.2.2.isSome then (s^42)^2 else s^42) = s^84 := by
  unfold slots tax;split_ifs <;> ring
theorem marginals {s : ℕ} (hs : 0 < s) (q : Coin (N m p)) :
    (if q.2.2.2.isSome then (s^42)^2 else s^42) *
    (FilterFan.event (s^84) (slots s) q).card = total (Coin (N m p)) (s^84) := by
  have h : slots s q ≤ s^84 := Nat.pow_le_pow_right hs (by unfold tax;split <;> decide)
  have g := FilterFan.single (slots s) q h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < slots s q by unfold slots;positivity)
  rw [← mul_assoc,actualSlots]
  exact g

end
end VFTEmulators.Gadget
