import EdgesDispatch
noncomputable section
open scoped Classical
namespace GraphRegularity.Cost

/-- Canonical reduced encodings satisfy the same magnitude bound.
Consequently the storage bound is independent of how the rational was obtained. -/
theorem reduced {x : ℝ} {b : ℕ} (h : Bits b x) :
    ∃ r : ℚ, (r:ℝ) = x ∧ r.num.natAbs ≤ 2^b ∧ r.den ≤ 2^b := by
  obtain ⟨p,q,hq,hp,hu,rfl⟩ := h
  have hn : q ≠ 0 := by exact_mod_cast hq
  have bound (z : ℤ) (hz : |(z:ℝ)| ≤ 2^b) : z.natAbs ≤ 2^b := by
    have k : |z| ≤ (2:ℤ)^b := by exact_mod_cast hz
    rw [← Int.natCast_natAbs] at k
    exact_mod_cast k
  refine ⟨Rat.divInt p q,Rat.cast_divInt p q,?_,?_⟩
  · by_cases e : p = 0
    · simp [e]
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr e)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd p hn))).trans (bound _ hp)
  · have d := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    rw [Int.natAbs_natCast] at d
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) d).trans (bound _ hu)

theorem binary_length {x : ℝ} {b : ℕ} (h : Bits b x) :
    ∃ r : ℚ, (r:ℝ) = x ∧ r.num.natAbs < 2^(b+1) ∧ r.den < 2^(b+1) := by
  obtain ⟨r,hr,hp,hq⟩ := reduced h
  have hl : (2:ℕ)^b < 2^(b+1) := pow_lt_pow_right₀ (by decide) (by omega)
  exact ⟨r,hr,hp.trans_lt hl,hq.trans_lt hl⟩

open Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ b : ℕ}
theorem query_length (ha : ∀ p, Bits b (A p)) (ht : Bits b τ)
    (r t : ℕ) (hr : r ≤ Fintype.card V ^ 2) (htm : t < trials (Fintype.card V)) :
    let z := state A τ Q (certificate Q κ) r t
    let B := oracleBits (Fintype.card V) b
    ∀ M ∈ Arithmetic.calls A τ Q z r,
      ∃ N : V × V → ℚ, ∀ p, (N p:ℝ) = M p ∧
        (N p).num.natAbs < 2^(B+1) ∧ (N p).den < 2^(B+1) := by
  intro z B M h
  choose N good using (fun p => binary_length
    (uniform_calls (Q := Q) (κ := κ) ha ht r t hr htm M h p))
  exact ⟨N,good⟩

/-- Prices for standard polynomial-time primitive operations and a
polynomial-time external oracle, given a bound on the word length. -/
def price (degree words : ℕ) := (words+1)^degree
def inputSize (n b : ℕ) := n*n*(2*(oracleBits n b+1)+1)+n
def bitSchedule (n κ b bits α β : ℕ) :=
  searchBudget n κ (price α bits) (price β (inputSize n b))

theorem bitCost (α β bits : ℕ)
    (ha : ∀ p, Bits b (A p)) (ht : Bits b τ) :
    let n := Fintype.card V
    let T := price α bits
    let U := price β (inputSize n b)
    (∀ k ≤ n^2, schedule A τ Q κ k T U ≤ bitSchedule n κ b bits α β) ∧
    ∀ r ≤ n^2, ∀ t < trials n,
    let z := state A τ Q (certificate Q κ) r t
    ∀ M ∈ Arithmetic.calls A τ Q z r, ∃ N : V × V → ℚ,
      (∀ p, (N p:ℝ) = M p) ∧
      ∑ p, ((N p).num.natAbs.log2+1+1+((N p).den.log2+1)) ≤ inputSize n b := by
  intro n T U
  refine ⟨fun k => schedule_le _ _ _ _ k T U,?_⟩
  intro r hr t htm z M h
  obtain ⟨N,g⟩ := query_length (κ := κ) (Q := Q) ha ht r t hr htm M h
  refine ⟨N,fun p => (g p).1,?_⟩
  apply le_trans (b := ∑ _p : V × V, (2*(oracleBits n b+1)+1))
  · apply Finset.sum_le_sum
    intro p _
    have l (a : ℕ) (ha : a < 2^(oracleBits n b + 1)) : a.log2 < oracleBits n b + 1 := by
      by_cases hz : a = 0
      · simp [hz]
      exact (Nat.log2_lt hz).mpr ha
    have x := l _ (g p).2.1
    have y := l _ (g p).2.2
    omega
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,smul_eq_mul]
    exact Nat.le_add_right _ _

end GraphRegularity.Cost
