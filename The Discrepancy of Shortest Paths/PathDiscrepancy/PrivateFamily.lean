import Mathlib.Tactic.NormNum
import PathDiscrepancy.PrivateRate
import PathDiscrepancy.PrivacyGrid

/-! Approved Corollaries 9.1 and D.1 on the shifted family. N counts the
split vertices. In particular s=2/3, k=9 and δ=1/9 are admissible. -/
namespace PathDiscrepancy.Grid
open Ordered Reconstruction Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Ω : Type*}

theorem private_family (trace : LarsenTrace.{0,0}) (sampling : Sampling R)
    (E : Events Ω) (s : R) (k : ℕ) (pos : 0 < k) (prob : s ≤ 1)
    (scale : 6 ≤ (k:R)*s) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ k ≤ d ∧
      N ≤ 2^73*j^6*k^4*d^4 ∧
      ∀ a δ : R, 1 < a → a ≤ 2 → 0 < δ → (k:R)*δ ≤ 1 →
        PrivateLower E (index K) a δ s d := by
  obtain ⟨C,K,g,big,_,log,h⟩ := privacy_family (Ω := Ω) trace sampling
    (max m (2^(3200+32*k^2)))
  have large := (le_max_right _ _).trans big
  have min := (le_max_left _ _).trans big
  obtain ⟨j,hj,lower,upper⟩ := bits large
  obtain ⟨d,kd,loss,rate⟩ := private_rate pos hj lower
  have card : Fintype.card (K × Bool) = 2*K.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm]
  have low : 2^j = 2 * 2^(j-1) := by
    conv => lhs; rw [show j = (j-1)+1 by omega,pow_succ,Nat.mul_comm]
  have high : 2^(j+1) = 2 * 2^j := by rw [pow_succ,Nat.mul_comm]
  refine ⟨C,K,j,d,?_⟩
  dsimp only
  rw [card]
  refine ⟨by omega,low.le.trans (Nat.mul_le_mul_left _ lower),
    (Nat.mul_lt_mul_of_pos_left upper (by decide : 0 < 2)).trans_eq high.symm,kd,?_,?_⟩
  · apply (Nat.mul_le_mul_left 2 rate).trans
    exact le_of_eq (by ring)
  intro a δ ha bound _ hd
  have gj : g ≤ j := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (log.trans_lt upper)
    omega
  exact h E a δ s k d j ⟨pos,kd,zero_le_one.trans ha.le,bound,prob,scale,hd⟩
    (by rw [Fintype.card_coe]; exact upper)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gj 2))).trans_lt loss)

theorem private_constants (trace : LarsenTrace.{0,0}) (sampling : Sampling R)
    (E : Events Ω) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (j d : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 2^j ≤ N ∧ N < 2^(j+1) ∧ 9 ≤ d ∧
      N ≤ 2^73*j^6*9^4*d^4 ∧ PrivateLower E (index K) (2:R) (1/9) (2/3) d := by
  obtain ⟨C,K,j,d,n,l,u,h,rate,bad⟩ :=
    private_family trace sampling E (2/3) 9 (by decide) (by norm_num) (by norm_num) m
  exact ⟨C,K,j,d,n,l,u,h,rate,bad _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end PathDiscrepancy.Grid
