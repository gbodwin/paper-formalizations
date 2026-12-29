import Mirror.Squares
namespace PolynomialVFT.Mirror

/-- Numeric inclusion test from Drop.range_exact, even allowing
nonprime bases. -/
def Prior (b q D : ℕ) := ∃ e : ℕ, 1 ≤ e ∧ b^e ≤ q ∧
  ((q-b^e)*(D-1) ≤ b^e ∨ (q-b^e)*(2*(e+1)) ≤ b^e)

variable {b q D M P A B C u v K p i j : ℕ}

theorem narrow (hb : 2 ≤ b) (hk : b ≤ K) (hM : 1 ≤ M) (hd : M < D)
    (hq : 2*K^M < q) (h : Prior b q D) :
    ∃ e, b^e ≤ q ∧ M*(q-b^e) ≤ b^e := by
  obtain ⟨e,he,hl,ha⟩ := h
  have hu : q ≤ 2*b^e := by
    rcases ha with h|h
    · have := (Nat.mul_le_mul_left (q-b^e) (by omega : 1 ≤ D-1)).trans h
      omega
    · have := (Nat.mul_le_mul_left (q-b^e) (by omega : 1 ≤ 2*(e+1))).trans h
      omega
  have hx : M < e := by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by omega : 0 < b) hh).trans (Nat.pow_le_pow_left hk M)
    omega
  refine ⟨e,hl,?_⟩
  rw [mul_comm]
  rcases ha with h|h
  · exact (Nat.mul_le_mul_left _ (by omega : M ≤ D-1)).trans h
  · exact (Nat.mul_le_mul_left _ (by omega : M ≤ 2*(e+1))).trans h

theorem close (ha : 2 ≤ A) (hm : 4*A ≤ M) (hu : 2*M < u)
    (he : 2*v + 3*A = 2*A*u+3)
    (hb : B ≤ u) (h1 : M*(u-B) ≤ B) (hc : C ≤ v) (h2 : M*(v-C) ≤ C) :
    (A-1)*B < C ∧ C < (A+1)*B := by
  have hb1 : u-B ≤ B := by
    have := (Nat.mul_le_mul_right (u-B) (by omega : 1 ≤ M)).trans h1
    omega
  have h3 := (Nat.mul_le_mul_right (u-B) hm).trans h1
  have hm1 : 4*(A*(u-B)) ≤ B := by rwa [← mul_assoc]
  have hu1 : C < (A+1)*B := by
    have hg := congrArg (A * ·) (show u = B+(u-B) by omega)
    rw [mul_add] at hg
    rw [add_mul,one_mul]
    rw [mul_assoc] at he
    omega
  have hv : 2*(v-C) < B := by
    have h4 : 2*(A+1) ≤ M := by omega
    have ht := ((Nat.mul_le_mul_right (v-C) h4).trans h2).trans_lt hu1
    rw [mul_comm 2 (A+1),mul_assoc] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  refine ⟨?_,hu1⟩
  have h5 : (A-1)*B + B = A*B := by rw [← Nat.succ_mul,show (A-1).succ = A by omega]
  have := Nat.mul_le_mul_left A hb
  rw [mul_assoc] at he
  omega

theorem separated (hp : p.Prime) (hb : 2 ≤ b) (hbp : b < p)
    (ha : A = p^(2*(j-i))) (hij : i < j)
    {e f : ℕ} (h1 : (A-1)*b^e < b^f) (h2 : b^f < (A+1)*b^e) : False := by
  have h3 : p ∣ A := by rw [ha]; exact dvd_pow_self _ (by omega)
  have h4 : 2 ≤ A := by
    rw [ha]
    exact hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have h5 : e ≤ f := by
    by_contra! h
    have := Nat.pow_le_pow_right (by omega : 0 < b) h.le
    have := Nat.mul_le_mul_right (b^e) (by omega : 1 ≤ A-1)
    omega
  rw [show b^f = b^(f-e)*b^e by rw [← pow_add,Nat.sub_add_cancel h5]] at h1 h2
  have h6 := Nat.lt_of_mul_lt_mul_right h1
  have h7 := Nat.lt_of_mul_lt_mul_right h2
  rw [show A = b^(f-e) by omega] at h3
  exact hbp.not_ge (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h3))

end PolynomialVFT.Mirror
