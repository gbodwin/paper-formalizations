import BodwinFlics.GeneralCycles

/-! §§2.3–2.4. An explicit form of the small constant in Lemma 14.
The bound d ≤ D n^(1/(k−1)) and all roots are cleared by integer powers. -/
namespace BodwinFlics
variable {k c i s n d D : ℕ}

theorem factorial_root (L : ℕ) : L^L ≤ L.factorial * 4^L := by
  apply (Nat.pow_succ_le_ascFactorial L L).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  apply Nat.mul_le_mul_left
  apply (Nat.choose_le_two_pow _ _).trans
  rw [show 4 = (2:ℕ)^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def cutoffPower (k c : ℕ) := (2*k+2*c)*(k-1)

/-- ε=1/s ≤ k/(64D) · n^(-(k+2c)/((k−1)(2k+2c))). -/
def Regime (k c n s D : ℕ) : Prop :=
  (64*D)^cutoffPower k c * n^(k+2*c) ≤ (k*s)^cutoffPower k c

theorem regime_of_max (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hi : i ≤ c) (hc : Regime k c n s D) : Regime k i n s D := by
  let I := cutoffPower k i
  let J := cutoffPower k c
  have hj : J ≠ 0 := by
    unfold J cutoffPower
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hcross : (k+2*i)*J ≤ (k+2*c)*I := by
    unfold J I cutoffPower
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith [Nat.mul_le_mul_left k hi]
  unfold Regime
  apply le_of_pow_le_pow_left₀ hj (Nat.zero_le _)
  calc
    _ = (64*D)^(I*J) * n^((k+2*i)*J) := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ (64*D)^(I*J) * n^((k+2*c)*I) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hcross)
    _ = ((64*D)^J * n^(k+2*c))^I := by rw [mul_pow _ _ I,← pow_mul,← pow_mul,mul_comm I J]
    _ ≤ ((k*s)^J)^I := Nat.pow_le_pow_left hc I
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm J I]

theorem regime_size (hk : 2 ≤ k) (hD : 1 ≤ D) (hd : d^(k-1) ≤ D^(k-1)*n)
    (hc : Regime k c n s D) : 64^(2*k+2*c) * (d^(2*c+1)*n) ≤ (k*s)^(2*k+2*c) := by
  let r := k-1
  let L := 2*k+2*c
  let b := 2*c+1
  have hh : (d^b*n)^r ≤ (D^L)^r * n^(k+2*c) := by
    calc
      _ = (d^r)^b * n^r := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm b r]
      _ ≤ (D^r*n)^b * n^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
      _ = (D^b)^r * n^(k+2*c) := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_comm r b,mul_assoc,← pow_add,
          show b+r = k+2*c by unfold b r; omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right hD (by unfold b L; omega)) _)
  apply le_of_pow_le_pow_left₀ (show r ≠ 0 by unfold r; omega) (Nat.zero_le _)
  calc
    _ = (64^L)^r * (d^b*n)^r := mul_pow _ _ _
    _ ≤ (64^L)^r * ((D^L)^r * n^(k+2*c)) := Nat.mul_le_mul_left _ hh
    _ = (64*D)^(L*r) * n^(k+2*c) := by rw [← mul_assoc, ← mul_pow, ← mul_pow,pow_mul]
    _ ≤ (k*s)^(L*r) := hc
    _ = _ := pow_mul _ _ _

theorem cutoff_of_regime (hk : 2 ≤ k) (hD : 1 ≤ D) (hd : d^(k-1) ≤ D^(k-1)*n)
    (hc : Regime k c n s D) :
    4^(c+1) * (d^(2*c+1)*n) * 8^(2*k+2*c) ≤
      (2*k+2*c).factorial * s^(2*k+2*c) := by
  let L := 2*k+2*c
  let M := d^(2*c+1)*n
  have h4 : 4^(c+1) ≤ 2^L := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^L by positivity)
  calc
    _ ≤ 2^L*M*8^L*4^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
    _ = 64^L*M := by
      rw [show (64:ℕ) = 2*8*4 by decide,mul_pow,mul_pow]
      ring
    _ ≤ (k*s)^L := regime_size hk hD hd hc
    _ = k^L*s^L := mul_pow _ _ _
    _ ≤ (L.factorial*4^L)*s^L := Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (by unfold L; omega : k ≤ L) _).trans (factorial_root L))
    _ = _ := by change L.factorial*4^L*s^L = L.factorial*s^L*4^L; ring

theorem all_cutoffs (hk : 2 ≤ k) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hd : d^(k-1) ≤ D^(k-1)*n) (h : Regime k (k/s) n s D) :
    Cutoffs k s n d :=
  fun _ hi => cutoff_of_regime hk hD hd (regime_of_max hk hn hi h)

theorem regime_output (hk : 2 ≤ k) (hs : 3 ≤ s) :
    Regime k c n s D ↔
      (64*D)^cutoffPower k c * (4*k*s*n)^(k+2*c) ≤
        4^(k+2*c) * (k*s)^(cutoffPower k c + (k+2*c)) := by
  have hpos : 0 < (4*k*s)^(k+2*c) := by positivity
  unfold Regime
  conv_lhs => rw [← Nat.mul_le_mul_right_iff hpos]
  rw [mul_pow (4*k*s),pow_add, show 4*k*s = 4*(k*s) by ring, mul_pow 4]
  constructor <;> intro h <;> convert h using 1 <;> ring

end BodwinFlics
