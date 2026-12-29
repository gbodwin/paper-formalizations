import Transfer.Wide

namespace PolynomialVFT.Range52

def cutoff (m R : ℕ) :=
  max (32*m+2) (max ((R+2)^m) ((2*m*max 512 (2*m))^m))

def coefficient (m R : ℕ) := 2^54*(cutoff m R)^7 + 8*m

variable {V : Type} [Fintype V] {m R q : ℕ}

/-- Above the cutoff, only one interval from Consecutive can be needed.
The alternative branch covers every remaining D. -/
theorem above_cutoff (hm : 1 ≤ m) (h : Consecutive m R)
    (rank : V ≃ Fin (Fintype.card V)) (hq : cutoff m R ≤ q)
    (hn : q ≤ Fintype.card V) :
    Supply rank q (Nat.clog q (Fintype.card V)) (8*m*q) := by
  let D := Nat.clog q (Fintype.card V)
  obtain ⟨ht,hu⟩ := max_le_iff.mp hq
  obtain ⟨hr,hb⟩ := max_le_iff.mp hu
  have : NeZero q := ⟨by omega⟩
  rcases hn.eq_or_lt with he|he
  · exact weaken (simple_case rank hn (Or.inl he.ge))
      (show 0 < 8*m*q from Nat.mul_pos (by omega) (by omega))
  by_cases hs : (2*m*max 4 D)^m ≤ 2*q
  · obtain ⟨p,hp,h1,h2,h3⟩ := preceding hm h (hr.trans (by omega)) hs
    exact weaken (near rank (by omega) he rfl hp h1 h2 h3) (Nat.mul_le_mul_right _ (by omega))
  have hd : max 512 (2*m) < max 4 D := by
    by_contra! hc
    have h1 := (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*m) hc) m).trans hb
    exact hs (h1.trans (by omega))
  have heq : max 4 D = D := by omega
  rw [heq] at hs
  have hvol : Fintype.card V ≤ q^D := Nat.le_pow_clog (by omega) _
  apply wide rank hm ht hn hvol (by omega)
  rw [pow_mul,pow_two]
  exact le_trans (show q ≤ (2*m*D)^m by omega)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) m)

/-- Same Supply interface as exact_range, with an explicit constant
once the fixed exponent and starting point are supplied. -/
theorem power_supply (hm : 1 ≤ m) (h : Consecutive m R)
    (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q)
    (hn : q ≤ Fintype.card V) :
    Supply rank q (Nat.clog q (Fintype.card V)) (coefficient m R*q) := by
  have : NeZero q := ⟨by omega⟩
  rcases le_total (cutoff m R) q with hq'|hq'
  · exact weaken (above_cutoff hm h rank hq' hn) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact weaken (bounded rank hq hn rfl)
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (2^54) (Nat.pow_le_pow_left hq' 7)).trans
      (Nat.le_add_right _ _)))

/-- The only citation input here is the proposition in Theorem 1,
p. 1 of arXiv:2107.14468v3. The proof does not invoke BHP. -/
theorem from_consecutive_155
    (h : ∀ t : ℕ, 1 ≤ t → ∃ p : ℕ, Nat.Prime p ∧ t^155 < p ∧ p < (t+1)^155) :
    ∃ C : ℕ, ∀ {U : Type} [Fintype U] (rank : U ≃ Fin (Fintype.card U)) (q : ℕ),
      1 < q → q ≤ Fintype.card U →
      Supply rank q (Nat.clog q (Fintype.card U)) (C*q) := by
  refine ⟨coefficient 155 1,?_⟩
  intro U _ rank q hq hn
  exact power_supply (m := 155) (R := 1) (by decide) h rank hq hn

theorem from_backward (h : Backward) :
    ∃ C : ℕ, ∀ {U : Type} [Fintype U] (rank : U ≃ Fin (Fintype.card U)) (q : ℕ),
      1 < q → q ≤ Fintype.card U →
      Supply rank q (Nat.clog q (Fintype.card U)) (C*q) :=
  exact_range (even_endpoint h)

end PolynomialVFT.Range52
