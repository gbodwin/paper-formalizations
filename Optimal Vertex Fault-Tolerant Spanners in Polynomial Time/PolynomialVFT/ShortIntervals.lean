import PolynomialVFT.AllRanges
noncomputable section
namespace PolynomialVFT.Range52
open Finset
attribute [local instance] Classical.propDecidable

/-- Integer instance of the Baker–Harman–Pintz short-interval conclusion,
restricted to even endpoints. This dependency is an explicit hypothesis. -/
def BHP : Prop := ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
  ∃ p : ℕ, p.Prime ∧ p < 2*q ∧ (2*q-p)^40 ≤ (2*q)^21

variable {V : Type} [Fintype V] {q D : ℕ}

theorem gap {g : ℕ} (hq : 512 ≤ q) (hg : g^40 ≤ (2*q)^21) : g^3 ≤ q^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 40 ≠ 0)).mp
  rw [pow_right_comm]
  refine (Nat.pow_le_pow_left hg 3).trans ?_
  rw [← pow_mul,mul_pow]
  have ht : 2^(21*3) ≤ q^17 := le_trans (by decide) (Nat.pow_le_pow_left hq 17)
  exact (Nat.mul_le_mul_right _ ht).trans (le_of_eq (by rw [← pow_add,← pow_mul]))

theorem split_cases (rank : V ≃ Fin (Fintype.card V)) (hq : 512^3 ≤ q)
    (hn : q < Fintype.card V) (hD : D = Nat.clog q (Fintype.card V))
    (hg : ∃ p, Nat.Prime p ∧ p < 2*q ∧ (2*q-p)^3 ≤ q^2) :
    Supply rank q D (12*q) := by
  by_cases hb : q ≤ D^3
  · have : NeZero q := ⟨by omega⟩
    exact large rank (by omega) hn.le (by rw [hD]; exact Nat.le_pow_clog (by omega) _)
      ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hq.trans hb)) hb
  obtain ⟨p,hp,hu,hg⟩ := hg
  have hh : 2*(2*q-p) ≤ q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,show q^3 = q*q^2 by ring]
    exact Nat.mul_le_mul (by omega) hg
  have hs : (2*q-p)*D ≤ q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,show q^3 = q^2*q by ring]
    exact Nat.mul_le_mul hg (le_of_not_ge hb)
  exact weaken (near rank (by omega) hn hD hp (by omega) hu (by omega)) (by omega)

/-- The original alphabet size and the exact ceiling in the collision
bound, for every 2 ≤ q ≤ n. Only the short-interval input is external. -/
theorem exact_range (h : BHP) : ∃ C : ℕ, ∀ {U : Type} [Fintype U]
    (rank : U ≃ Fin (Fintype.card U)) (q : ℕ), 1 < q → q ≤ Fintype.card U →
    Supply rank q (Nat.clog q (Fintype.card U)) (C*q) := by
  obtain ⟨Q,hQ⟩ := h
  let K := max Q (512^3)
  let C := 2^54 * K^7 + 12
  refine ⟨C,?_⟩
  intro U _ rank q hq hn
  have : NeZero q := ⟨by omega⟩
  have hc : 12*q ≤ C*q := Nat.mul_le_mul_right _ (by unfold C;omega)
  by_cases he : Fintype.card U ≤ q
  · exact weaken (simple_case rank hn (Or.inl he)) (by omega)
  by_cases hb : q ≤ K
  · exact weaken (bounded rank hq hn rfl)
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (2^54) (Nat.pow_le_pow_left hb 7)).trans
        (Nat.le_add_right _ _)))
  have hlo := lt_of_not_ge hb
  have hu := (le_max_right Q (512^3)).trans hlo.le
  obtain ⟨p,hp,ht,hg⟩ := hQ q ((le_max_left Q (512^3)).trans hlo.le)
  exact weaken (split_cases rank hu (lt_of_not_ge he) rfl ⟨p,hp,ht,gap (by omega) hg⟩) hc

/-- With unrestricted alphabet sizes the multiplicative balance clause
of Definition 3 already fails for arbitrarily large finite domains. -/
theorem obstruction (C n : ℕ) (hn : 2 ≤ n) :
    ∃ q, n < q ∧ Nat.clog q n = 1 ∧ ∀ h : Fin n → ZMod q,
      ∃ y, C*n < q*count (fun x => h x = y) := by
  let q := (C+2)*n
  have hq : n < q := by unfold q; nlinarith [Nat.zero_le (C*n)]
  refine ⟨q,hq,Nat.clog_eq_one hn hq.le,fun h => ?_⟩
  let x : Fin n := ⟨0,by omega⟩
  refine ⟨h x,?_⟩
  have hh : 0 < count (fun z => h z = h x) := by
    rw [count_def]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact lt_of_lt_of_le (show C*n < q by unfold q; nlinarith) (Nat.le_mul_of_pos_right q hh)
end PolynomialVFT.Range52
