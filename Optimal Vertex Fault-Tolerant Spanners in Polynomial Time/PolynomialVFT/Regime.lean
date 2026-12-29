import PolynomialVFT.Relabel
namespace PolynomialVFT.Separate

def big (q B L : ℕ) := 4096 ≤ q ∧ B ≤ q ∧ L ≤ q^4
def limit (q B L : ℕ) := 2^54 * B^7 * q^4 * L^2
def size (q B L : ℕ) := 2^23 * B^4 * q^4 * L * (stages L)^3

variable {q B L K : ℕ}

theorem sixth (a : ℕ) : (a+2)^6 ≤ 2^20*2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases h : a < 7
    · interval_cases a <;> decide
    have hh := Nat.pow_le_pow_left (show 9*(a+1+2) ≤ 10*(a+2) by omega) 6
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2 a]
    norm_num at hh ih ⊢
    omega

theorem control (hl : 1 ≤ L) (hb : 1 ≤ B) (h : ¬big q B L) :
    q^2*(stages L)^3 ≤ 2^29 * B^2 * L := by
  by_cases hc : q ≤ 4096*B
  · apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (stages_cube hl))
    exact le_of_eq (by ring)
  have hd : q^4 ≤ L := by
    unfold big at h
    omega
  have he : (stages L)^6 ≤ 2^20*L :=
    (sixth _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have hz : q^2*(stages L)^3 ≤ 2^10*L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul]
    apply le_trans (Nat.mul_le_mul hd he)
    exact le_of_eq (by ring)
  exact hz.trans (Nat.mul_le_mul_right _ (by nlinarith))

theorem small_size (hl : 1 ≤ L) (hb : 1 ≤ B) (h : ¬big q B L)
    (hk : K ≤ size q B L) : 4*B*K*q^2 ≤ limit q B L := by
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
  unfold size limit
  have hh := Nat.mul_le_mul_left (4*B*(2^23*B^4*q^4*L)) (control hl hb h)
  convert hh using 1 <;> ring

theorem standard_size (hl : 1 ≤ L) (hb : 1 ≤ B)
    (hk : K ≤ size q B L) : K ≤ limit q B L := by
  unfold size at hk
  unfold limit
  apply hk.trans
  apply le_trans (Nat.mul_le_mul_left _ (stages_cube hl))
  rw [show 2^23 * B^4 * q^4 * L * (32*L) = 2^28 * B^4 * q^4 * L^2 by ring]
  gcongr
  · decide
  · decide

theorem big_size (h : big q B L) (hl : 1 ≤ L)
    (hk : K ≤ size q B L) : K ≤ (q/40)^40 := by
  obtain ⟨hq,hb,hd⟩ := h
  have ht : q ≤ (q/40)^2 := by
    have hu : 102 ≤ q/40 := by omega
    nlinarith only [Nat.mod_add_div q 40,Nat.mod_lt q (by decide : 0 < 40),hu]
  apply le_trans _ (show q^20 ≤ (q/40)^40 by
    simpa only [← pow_mul] using Nat.pow_le_pow_left ht 20)
  have hm : 2^28 ≤ q^4 := (show 2^28 ≤ 4096^4 by decide).trans (Nat.pow_le_pow_left hq 4)
  unfold size at hk
  apply hk.trans
  apply le_trans (Nat.mul_le_mul_left _ (stages_cube hl))
  rw [show 2^23 * B^4 * q^4 * L * (32*L) = 2^28 * B^4 * q^4 * L^2 by ring]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm
    (Nat.pow_le_pow_left hb _))) (Nat.pow_le_pow_left hd _))
  exact le_of_eq (by ring)
end PolynomialVFT.Separate
