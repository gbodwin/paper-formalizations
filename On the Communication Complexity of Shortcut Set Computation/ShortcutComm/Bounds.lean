import ShortcutComm.Dags
import ShortcutComm.Small

/-! Explicit polylogarithmic bounds and rational failure accounting
for Theorem 3. There is no hidden dependence on D or n in the constants. -/

namespace ShortcutComm.Upper

def width (n : ℕ) := Nat.clog 2 (n+1)
def amp (n t : ℕ) := (t+4) * width n
def constant (t : ℕ) := 1000000 * (t+5)^2
def allowance (n t : ℕ) := constant t * (width n+1)^2

variable {n t D d c m : ℕ}

theorem high (hn : 1 ≤ n) (t : ℕ) : n*n*4 * n^t ≤ 2^(amp n t) := by
  have h := Nat.le_pow_clog (b := 2) (by decide) (n+1)
  have h1 : n ≤ 2^(width n) := le_trans (Nat.le_succ n) h
  have h2 : 2 ≤ 2^(width n) := le_trans (by omega) h
  calc
    _ = n^t * (n*n*(2*2)) := by ring
    _ ≤ (2^width n)^t * ((2^width n)*(2^width n)*((2^width n)*(2^width n))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h1 t) (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul h2 h2))
    _ = (2^width n)^(t+4) := by rw [pow_add]; ring
    _ = 2^(amp n t) := by rw [amp,Nat.mul_comm (t+4),pow_mul]

theorem shrink_error {Ω : Type} {s : Finset Ω} {P : Ω → Prop} (hn : 1 ≤ n)
    (h : Chance.Bound s P (n*n*4) (2^amp n t)) : Chance.Bound s P 1 (n^t) := by
  unfold Chance.Bound at *
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*n*4 from Nat.mul_pos (Nat.mul_pos hn hn) (by decide))
  rw [← Nat.mul_assoc,Nat.one_mul]
  exact le_trans (Nat.mul_le_mul_right _ (high hn t)) h

theorem envelope (n t : ℕ) :
    1000000 ≤ allowance n t ∧
    64 * Dags.edgeFactor n (amp n t) + 2 ≤ allowance n t ∧
    8 * width n + 16 * Dags.bitFactor n (amp n t) ≤ allowance n t := by
  let l := width n
  let h := amp n t
  let b := (t+5) * (l+1)
  have hp : 1 ≤ b := Nat.mul_pos (by omega) (by omega)
  have hl : l ≤ b := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hh : h ≤ b := Nat.mul_le_mul (by omega : t+4 ≤ t+5) (Nat.le_succ l)
  have hsq : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have he : allowance n t = 1000000 * b^2 := by unfold allowance constant b l; ring
  have h64 : 64*h+1 ≤ 65*b := by omega
  have h32 : 32*h+1 ≤ 33*b := by omega
  have hmul : (64*h+1)*(32*h+1) ≤ 2145*b^2 := by
    exact le_trans (Nat.mul_le_mul h64 h32) (le_of_eq (by ring))
  have hmul' : (44+(64*h+1)*16)*l ≤ 1084*b^2 := by
    exact le_trans (Nat.mul_le_mul (show 44+(64*h+1)*16 ≤ 1084*b by omega) hl)
      (le_of_eq (by ring))
  rw [he]
  change 1000000 ≤ _ ∧ 64 * ((l+1+(64*h+1)*(32*h+1)) + (l+1+2*(32*h+1))) + 2 ≤ _ ∧
    8*l + 16 * (68*l+(44+(64*h+1)*16)*l) ≤ _
  omega

theorem cost (hn : D^3 ≤ n) (hd : D ≤ 4*d) (hc : c ≤ 8 * n * width n)
    (hm : m*d^2 ≤ Dags.bitFactor n (amp n t) * n^2) :
    (c + m) * D^2 ≤ allowance n t * n^2 := by
  have h2 : D^2 ≤ n := by
    by_cases h : D = 0
    · simp [h]
    · exact le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) hn
  calc
    _ = c * D^2 + m * D^2 := Nat.add_mul _ _ _
    _ ≤ 8 * n * width n * n + m * (4*d)^2 :=
      Nat.add_le_add (Nat.mul_le_mul hc h2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))
    _ = 8 * width n * n^2 + 16 * (m*d^2) := by ring
    _ ≤ 8 * width n * n^2 + 16 * (Dags.bitFactor n (amp n t) * n^2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
    _ = (8 * width n + 16 * Dags.bitFactor n (amp n t)) * n^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (envelope n t).2.2

theorem size (hn : D^3 ≤ n) (hd : D ≤ 4*d) (hc : c ≤ 2 * n)
    (hm : m*d^3 ≤ Dags.edgeFactor n (amp n t) * n^2) :
    (m + c) * D^3 ≤ allowance n t * n^2 := by
  calc
    _ = m * D^3 + c * D^3 := Nat.add_mul _ _ _
    _ ≤ m * (4*d)^3 + 2*n*n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)) (Nat.mul_le_mul hc hn)
    _ = 64 * (m*d^3) + 2*n^2 := by ring
    _ ≤ 64 * (Dags.edgeFactor n (amp n t) * n^2) + 2*n^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _
    _ = (64 * Dags.edgeFactor n (amp n t) + 2) * n^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (envelope n t).2.1

end ShortcutComm.Upper
