import PolynomialVFT.Boundary
namespace PolynomialVFT.Conditional

/-- Recover the position digit at q-1, then undo its transposition. -/
def exchange (a b x : ℕ) : ℕ := if x = a then b else if x = b then a else x

theorem exchange_inv (a b x : ℕ) : exchange a b (exchange a b x) = x := by
  unfold exchange
  split_ifs <;> omega

def slots : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, q => q * slots d (q-1)

def nested : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d+1, q, i, x => exchange (q-1) (i%q) (nested d (q-1) (i/q) x)

theorem nested_inj (d q i : ℕ) : Function.Injective (nested d q i) := by
  induction d generalizing q i with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro x y he
    rw [nested,nested] at he
    exact ih _ _ (Function.LeftInverse.injective (exchange_inv _ _) he)

theorem nested_fixed {d q x : ℕ} (hd : d ≤ q) (hx : q ≤ x) (i : ℕ) :
    nested d q i x = x := by
  induction d generalizing q i with
  | zero => rfl
  | succ d ih =>
    have hm := Nat.mod_lt i (by omega : 0 < q)
    rw [nested,ih (by omega) (by omega)]
    unfold exchange
    split_ifs <;> omega

theorem nested_lt {d q x : ℕ} (hd : d ≤ q) (hx : x < q) (i : ℕ) :
    nested d q i x < q := by
  by_contra! h
  have he := nested_inj d q i (nested_fixed hd h i)
  omega

theorem recover {d q i j : ℕ} (hd : d ≤ q) (hi : i < slots d q) (hj : j < slots d q)
    (he : ∀ x, x < q → nested d q i x = nested d q j x) : i = j := by
  induction d generalizing q i j with
  | zero => simp [slots] at hi hj; omega
  | succ d ih =>
    have hp : 0 < q := by omega
    have ht := he (q-1) (by omega)
    rw [nested,nested,nested_fixed (by omega) le_rfl,nested_fixed (by omega) le_rfl] at ht
    have hm : i%q = j%q := by simpa [exchange] using ht
    rw [slots,mul_comm] at hi hj
    have hdiv := ih (by omega : d ≤ q-1) ((Nat.div_lt_iff_lt_mul hp).mpr hi)
      ((Nat.div_lt_iff_lt_mul hp).mpr hj) (by
        intro x hx
        have ha := he x (by omega)
        rw [nested,nested,hm] at ha
        exact Function.LeftInverse.injective (exchange_inv _ _) ha)
    have hh := Nat.mod_add_div i q
    rw [hm,hdiv,Nat.mod_add_div] at hh
    exact hh.symm

theorem log_room {q : ℕ} (h : 5 ≤ q) : 8*Nat.clog 2 q*q ≤ slots 4 q := by
  by_cases he : q = 5
  · subst q; decide
  rw [slots,mul_comm q]
  apply Nat.mul_le_mul_right
  have ha : Nat.clog 2 q ≤ q := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [slots,mul_one]
  have hb := Nat.mul_le_mul (by omega : 4 ≤ q-2) (by omega : 3 ≤ q-3)
  have hc := Nat.mul_le_mul_left (q-1) hb
  have ht : q-1-1=q-2 := by omega
  have hu : q-1-1-1=q-3 := by omega
  rw [ht,show q-2-1=q-3 by omega]
  omega

end PolynomialVFT.Conditional
