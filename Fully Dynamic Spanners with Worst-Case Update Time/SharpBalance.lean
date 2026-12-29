import SharpDense
namespace DynamicSpanners.Sharp

/-- Dyadic family n = 2^L with L = 2^l. P/D and Q/D are the
printed first-layer width and threshold exponents, before log factors. -/
def L (l : ℕ) := 2^l
def order (l : ℕ) := 2^(L l)
def D (l : ℕ) := 9*3^l - 6*L l
def P (l : ℕ) := 5*3^l - 2*L l
def Q (l : ℕ) := 5*3^l - 4*L l
def raw (l r : ℕ) := 2^(l*D l + L l*r)

/-- Both adjacent integer roundings satisfy this envelope. -/
def Rounds (l r x : ℕ) :=
  0 < x ∧ (x-1)^D l ≤ raw l r ∧ raw l r ≤ (x+1)^D l

theorem denominator (l : ℕ) : 0 < D l := by
  have h : L l ≤ 3^l := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
  have p : 0 < 3^l := Nat.pow_pos (by decide)
  unfold D; omega

theorem rounding_exists (l r : ℕ) : ∃ x, Rounds l r x := by
  let a := raw l r
  have ap : 0 < a := Nat.pow_pos (by decide)
  have hd := denominator l
  have ex : ∃ x : ℕ, a ≤ x ^ D l := ⟨a,Nat.le_self_pow hd.ne' _⟩
  let x := Nat.find ex
  have h : a ≤ x ^ D l := Nat.find_spec ex
  have xp : 0 < x := by
    by_contra! bad
    rw [show x=0 by omega,Nat.zero_pow hd] at h
    omega
  exact ⟨x,xp,(Nat.lt_of_not_ge (Nat.find_min ex (show x-1 < x by omega))).le,
    h.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)⟩

theorem rounded {l r x : ℕ} (h : Rounds l r x) :
    x^D l ≤ 2^((l+1)*D l + L l*r) ∧ raw l r ≤ 2^D l*x^D l := by
  obtain ⟨pos,lo,hi⟩ := h
  constructor
  · rw [show (l+1)*D l + L l*r = D l + (l*D l+L l*r) by ring,Nat.pow_add]
    by_cases hx : x = 1
    · rw [hx,Nat.one_pow]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    apply (Nat.pow_le_pow_left (by omega : x ≤ 2*(x-1)) (D l)).trans
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ lo
  · rw [← Nat.mul_pow]
    exact hi.trans (Nat.pow_le_pow_left (by omega) _)

theorem slack {l : ℕ} (big : 128 ≤ l) : 40*(l+1) ≤ L l ∧ 96+64*l < L l := by
  have a : 128*l ≤ l^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ big
  have b := Plan.exp_sq (show 4 ≤ l by omega)
  unfold L; omega

theorem gap {l : ℕ} (big : 128 ≤ l) :
    5*P l ≤ 3*D l ∧ Q l + 2*L l = P l ∧ 5*D l ≤ L l*(2*L l) := by
  have h : 4*L l ≤ 3^l ∧ 45*3^l ≤ 4^l := by
    unfold L
    induction l, big using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
      omega
  have z : L l*(2*L l) = 2*4^l := by
    unfold L
    rw [Nat.mul_left_comm,← Nat.mul_pow]
  unfold P D Q
  omega

theorem balance {l s d : ℕ} (big : 128 ≤ l)
    (width : Rounds l (P l) s) (threshold : Rounds l (Q l) d) :
    s^8 ≤ (order l)^5 ∧ 8*d ≤ s := by
  obtain ⟨upper,eq,lower⟩ := gap big
  have wide := (rounded width).1
  have narrow := (rounded threshold).1
  have dp := denominator l
  constructor
  · have a := Nat.mul_le_mul_right (D l) (slack big).1
    have b := Nat.mul_le_mul_left (L l) upper
    rw [Nat.mul_assoc] at a
    rw [Nat.mul_left_comm,Nat.mul_left_comm (L l) 3] at b
    have coeff : ((l+1)*D l + L l*P l)*8 ≤ L l*5*D l := by
      rw [show L l*5*D l = 5*(L l*D l) by ring]
      omega
    apply Nat.le_of_not_gt
    intro bad
    have h := Nat.pow_lt_pow_left bad dp.ne'
    unfold order at h
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 8, Nat.pow_mul s] at h
    rw [← Nat.mul_assoc (L l) 5] at h
    have z := Nat.pow_le_pow_left wide 8
    rw [← Nat.pow_mul 2 _ 8] at z
    exact Nat.not_lt_of_ge (z.trans (Nat.pow_le_pow_right (by decide) coeff)) h
  · have coeff : D l + (3*D l + ((l+1)*D l + L l*Q l)) ≤ l*D l + L l*P l := by
      rw [← eq,Nat.mul_add (L l),show (l+1)*D l=l*D l+D l by ring]
      omega
    have z : (8*d)^D l ≤ s^D l := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^D l from Nat.pow_pos (by decide))
      apply le_trans _ (rounded width).2
      rw [Nat.mul_pow,show (8:ℕ)=2^3 by decide,← Nat.pow_mul]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ narrow))
      rw [← Nat.pow_add,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) coeff
    exact Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge z (Nat.pow_lt_pow_left bad dp.ne')
end DynamicSpanners.Sharp
