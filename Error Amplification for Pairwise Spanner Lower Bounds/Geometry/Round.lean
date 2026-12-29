import Geometry.Pack
import Geometry.Line
open Final
open scoped Classical
namespace Geometry
noncomputable section

lemma fit {c d B : ℕ} (pc : 0 < c) (pd : 0 < d) (h : c ≤ B) :
    ∃ t : ℕ, 0 < t ∧ c*t^d ≤ B ∧ B ≤ 2^d*(c*t^d) := by
  have ex : ∃ u : ℕ, B < c*u^d := by
    have l : B+1 ≤ (B+1)^d := by simpa using Nat.pow_le_pow_right (Nat.succ_pos B) pd
    exact ⟨B+1,l.trans (Nat.le_mul_of_pos_left _ pc)⟩
  let u := Nat.find ex
  have up : B < c*u^d := Nat.find_spec ex
  have hu : 1 < u := by
    by_contra! bad
    have lo := Nat.mul_le_mul_left c (Nat.pow_le_pow_left bad d)
    simp only [one_pow,mul_one] at lo
    omega
  have low : ¬ B < c*(u-1)^d := Nat.find_min ex (show u-1 < u by omega)
  refine ⟨u-1,by omega,by omega,up.le.trans ?_⟩
  have l := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show u ≤ 2*(u-1) by omega) d)
  rw [mul_pow,mul_left_comm] at l
  exact l

variable {n s : ℕ}
lemma planar_start {t : ℕ} (pn : 0 < n) (cap : s^2 ≤ n) (tl : 84*n*t^22 ≤ s^4) :
    84*t^22 ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ pn
  rw [mul_right_comm]
  exact tl.trans (by simpa only [← pow_mul,show 2*2 = 4 by rfl,sq n] using
    Nat.pow_le_pow_left cap 2)

lemma spatial_start {t : ℕ} (pn : 0 < n) (cap : s^16 ≤ n^9) (tl : 84*n*t^33 ≤ s^3) :
    84*t^48 ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pn (n := 16))
  calc
    _ = 84^11*(t^528*n^16) := by ring
    _ ≤ 84^16*(t^528*n^16) := Nat.mul_le_mul_right _ (by decide)
    _ = (84*n*t^33)^16 := by ring
    _ ≤ (s^3)^16 := Nat.pow_le_pow_left tl _
    _ = (s^16)^3 := by ring
    _ ≤ (n^9)^3 := Nat.pow_le_pow_left cap _
    _ = _ := by ring

theorem planar_all (hs : 2 ≤ s) (sn : s ≤ n) (cap : s^2 ≤ n) :
    Supply n s 10 4 loss := by
  have pn : 0 < n := by omega
  by_cases big : 84*n ≤ s^4
  · obtain ⟨t,pt,tl,tu⟩ := fit (d := 22) (by positivity) (by decide) big
    obtain ⟨z,pz,zl,zu⟩ := fit (d := 4) (by positivity) (by decide) (planar_start pn cap tl)
    apply planar pt pz (by rwa [← mul_assoc])
    · apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      calc
        _ ≤ 84*84*t^44*z^4 := by
          rw [mul_pow,mul_pow,← pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2^4 ≤ 84*84))
        _ = 84*(84*t^22*z^4)*t^22 := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zl)).trans tl
    · have price : n^10*s^4 ≤ (loss*(t^24*z^4))^11 := by
        calc
          _ = n^10*(s^4)^1 := by ring
          _ ≤ n^10 * (2^22*(84*n*t^22))^1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tu _)
          _ = (2^22*84*t^22)^1*n^11 := by ring
          _ ≤ (2^22*84*t^22)^1*(2^4*(84*t^22*z^4))^11 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zu _)
          _ = ((2^22*84)^1*(2^4*84)^11) * (t^24*z^4)^11 := by ring
          _ ≤ _ := by
            rw [mul_pow loss]
            exact Nat.mul_le_mul_right _ (by decide)
      exact_mod_cast price
  · apply small hs sn
    calc
      _ = n^10*(s^4)^1 := by ring
      _ ≤ n^10*(84*n)^1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge big) _)
      _ = 84^1*n^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem spatial_all (hs : 2 ≤ s) (sn : s ≤ n) (cap : s^16 ≤ n^9) :
    Supply n s 9 6 loss := by
  have pn : 0 < n := by omega
  by_cases big : 84*n ≤ s^3
  · obtain ⟨t,pt,tl,tu⟩ := fit (d := 33) (by positivity) (by decide) big
    obtain ⟨z,pz,zl,zu⟩ := fit (d := 3) (by positivity) (by decide) (spatial_start pn cap tl)
    apply spatial pt pz (by rwa [← mul_assoc])
    · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      calc
        _ ≤ 84*84*t^81*z^3 := by
          rw [mul_pow,mul_pow,← pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2^3 ≤ 84*84))
        _ = 84*(84*t^48*z^3)*t^33 := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zl)).trans tl
    · have price : n^9*s^6 ≤ (loss*(t^54*z^3))^11 := by
        calc
          _ = n^9*(s^3)^2 := by ring
          _ ≤ n^9 * (2^33*(84*n*t^33))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tu _)
          _ = (2^33*84*t^33)^2*n^11 := by ring
          _ ≤ (2^33*84*t^33)^2*(2^3*(84*t^48*z^3))^11 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zu _)
          _ = ((2^33*84)^2*(2^3*84)^11) * (t^54*z^3)^11 := by ring
          _ ≤ _ := by
            rw [mul_pow loss]
            exact Nat.mul_le_mul_right _ (by decide)
      exact_mod_cast price
  · apply small hs sn
    calc
      _ = n^9*(s^3)^2 := by ring
      _ ≤ n^9*(84*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge big) _)
      _ = 84^2*n^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem families : Extension.Family (10/11) (4/11) loss 2 ∧
    Extension.Family (9/11) (6/11) loss 2 :=
  windows le_rfl (by norm_num [loss]) (fun _ _ hs sn _ h => planar_all hs sn h)
    (fun _ _ hs sn _ h => spatial_all hs sn h)
end
end Geometry
