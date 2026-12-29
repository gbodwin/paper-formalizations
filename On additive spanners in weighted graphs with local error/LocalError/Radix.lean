import LocalError.PackedMeter
namespace LocalError.Meter
open DP Bits Bernoulli
variable {n d p : ℕ}

def rows (n : ℕ) := 2*(n*(3*n)+3*n)
def repeats (n p : ℕ) := n^2+1+(p+1)
def cellBits (n : ℕ) := 3*n*n*rows n
def wordBits (n p : ℕ) := (cellBits n+cellBits n)*blocks*repeats n p

theorem rows_bound {t : ℕ} (ht : t ≤ 3*n) (a : ℕ) : horizon n t a ≤ rows n := by
  unfold horizon rows
  have := (min_le_right a t).trans ht
  gcongr

theorem repeat_bound (n p : ℕ) : rounds n p ≤ repeats n p := by
  unfold rounds repeats
  have := Nat.log2_le_self (n^2)
  omega

theorem width_bound (n : ℕ) : width n ≤ n := by
  unfold width
  split
  · omega
  have := Nat.log2_le_self (n-1)
  omega

theorem block_bound (hd : d ≤ 3*n) :
    blockBits n d ≤ (cellBits n + cellBits n)*blocks := by
  have hs : n ≤ 3*n := by omega
  have h1 := (width_bound n).trans hs
  have h2 := (width_bound d).trans hd
  have h3 := rows_bound hs (6*d)
  have h4 := rows_bound hd 6
  unfold blockBits cellBits
  gcongr

theorem word_bound (hd : d ≤ 3*n) (p : ℕ) :
    width (stackSize n d (rounds n p)) ≤ wordBits n p :=
  (bit_limit ..).trans (Nat.mul_le_mul (block_bound hd) (repeat_bound n p))

theorem partial_power {m k i : ℕ} (hm : m ≤ 2^k) (hi : i ≤ n) :
    m^i ≤ 2^(k*n) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by positivity) hi)

theorem label_bits {t i : ℕ} (ht : t ≤ 3*n) (hi : i ≤ rows n) :
    (t^n)^i ≤ 2^cellBits n :=
  partial_power (partial_power (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht)) le_rfl) hi

theorem radix_bits (hd : d ≤ 3*n) {i j : ℕ} (hi : i ≤ blocks) (hj : j ≤ repeats n p) :
    ((labels n n (6*d)*labels n (d*1) 6)^i)^j ≤ 2^wordBits n p := by
  have hu : n ≤ 3*n := by omega
  unfold wordBits
  apply partial_power _ hj
  apply partial_power _ hi
  rw [pow_add]
  simp only [labels,Fintype.card_fin,mul_one]
  exact Nat.mul_le_mul (label_bits hu (rows_bound hu _)) (label_bits hd (rows_bound hd _))

theorem power_code {n p : ℕ} (hn : 0 < n) :
    let j := rounds n p
    let d := (fifth n)^2
    stackSize n d j ≤ 2^wordBits n p ∧
      ∀ f : Packed n j (p+1), ∀ i, (f i).val < 2^wordBits n p := by
  have hw := word_bound (fifth_spec hn).2.1 p
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact ⟨(capacity _).trans h,fun f i => (f i).isLt.trans_le h⟩
end LocalError.Meter
