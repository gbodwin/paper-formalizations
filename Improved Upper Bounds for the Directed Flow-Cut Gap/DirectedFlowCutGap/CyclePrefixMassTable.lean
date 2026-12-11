import DirectedFlowCutGap.CyclePrefixCertificate

/-! A finite table suffices to specify the cyclic cardinality-class certificate. -/
namespace DirectedFlowCutGap.CyclePrefixMassTable

open scoped BigOperators NNReal
open CircularCoverRounding
open CyclePrefixCertificate (Certificate)
open UniformCycleEdgeFactor (arc)

private abbrev Edge (n : ℕ) := Fin n × Fin n

private def mass {n : ℕ} [NeZero n] (x : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => mass x i + x (Fin.ofNat n i)

private theorem mass_range {n : ℕ} [NeZero n] (x : Fin n → ℤ) (start length : ℕ) :
    mass x (start+length) = mass x start + ∑ j ∈ Finset.range length, x (Fin.ofNat n (start+j)) := by
  induction length with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,mass,ih,Finset.sum_range_succ]
    omega

private theorem mass_period {n : ℕ} [NeZero n] (x : Fin n → ℤ) (start : ℕ) :
    mass x (start+n) = mass x start + ∑ i : Fin n, x i := by
  induction start with
  | zero =>
    simp only [Nat.zero_add,mass]
    rw [show mass x n = ∑ j ∈ Finset.range n, x (Fin.ofNat n j) by simpa [mass] using mass_range x 0 n]
    simpa [Fin.ofNat_eq_cast,Fin.val_natCast] using (Fin.sum_univ_eq_sum_range (fun j => x (Fin.ofNat n j)) n).symm
  | succ i ih =>
    have same : Fin.ofNat n (i+n) = Fin.ofNat n i := by
      apply Fin.ext
      simp [Nat.add_mod_right]
    rw [Nat.succ_add,mass,ih,mass,same]
    omega

/-- One nonnegative weight per cardinality and one bounded numerator for
each arc and cardinality. The interval inequalities are finite linear tests. -/
structure Table (n : ℕ) [NeZero n] (w : Edge n → ℝ≥0) (factor : ℕ) where
  size : Fin (n+1) → ℕ
  entry : Fin (n+1) → Fin n → ℤ
  positive : 0 < ∑ k, size k
  lower : ∀ k i, 0 ≤ entry k i
  upper : ∀ k i, entry k i ≤ size k
  totals : ∀ k, (∑ i, entry k i) = (k.val : ℤ)*size k
  intervals : ∀ (k : Fin (n+1)) (s : Fin n) (length : ℕ) (short : length < n),
    1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w →
      (size k : ℤ) ≤ ∑ j ∈ Finset.range length, entry k (Fin.ofNat n (s.val+j))
  caps : ∀ i,
    ((∑ k, entry k i : ℤ) : ℝ) ≤ ((∑ k, size k : ℕ) : ℝ)*(factor : ℝ)*(w (arc i) : ℝ)

def Table.toCertificate {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (T : Table n w factor) : Certificate n w factor where
  size := T.size
  classPrefix k := {
    mass := mass (T.entry k)
    increment_nonneg i := by
      rw [mass]
      have := T.lower k (Fin.ofNat n i)
      omega
    increment_le i := by
      rw [mass]
      have := T.upper k (Fin.ofNat n i)
      omega
    period i := by rw [mass_period,T.totals] }
  positive := T.positive
  covers k s length short active := by
    dsimp
    rw [mass_range]
    have := T.intervals k s length short active
    omega
  caps i := by
    dsimp
    have entries : (∑ k, (mass (T.entry k) (i.val+1) - mass (T.entry k) i.val)) = ∑ k, T.entry k i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mass,show Fin.ofNat n i.val = i by apply Fin.ext; simp]
      omega
    rw [entries]
    exact T.caps i

theorem Table.edge_rounding {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (T : Table n w factor) : HasEdgeRoundingFactor (UniformCycleEdgeFactor.cycle n) w (factor : ℝ) :=
  CyclePrefixCertificate.edge_rounding T.toCertificate

end DirectedFlowCutGap.CyclePrefixMassTable
