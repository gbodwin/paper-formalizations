import DirectedFlowCutGap.CyclePrefixMassTable
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Rational tables can be scaled to the integer shifted-cut certificate. -/
namespace DirectedFlowCutGap.CycleRationalMassTable

open scoped BigOperators NNReal NNRat
open UniformCycleEdgeFactor (cycle arc)
open CyclePrefixMassTable (Table)

private abbrev Edge (n : ℕ) := Fin n × Fin n

private theorem scale_integer (m : ℕ) (q : ℚ) (dvd : q.den ∣ m) :
    ∃ z : ℤ, (z : ℚ) = (m : ℚ)*q := by
  obtain ⟨d,rfl⟩ := dvd
  refine ⟨q.num*(d : ℤ),?_⟩
  have nz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have numerator := (div_eq_iff nz).mp q.num_div_den
  push_cast
  rw [numerator]
  ring

structure RationalTable (n : ℕ) [NeZero n] (w : Edge n → ℝ≥0) (factor : ℕ) where
  size : Fin (n+1) → ℚ
  entry : Fin (n+1) → Fin n → ℚ
  size_nonnegative : ∀ k, 0 ≤ size k
  normalized : (∑ k, size k) = 1
  lower : ∀ k i, 0 ≤ entry k i
  upper : ∀ k i, entry k i ≤ size k
  totals : ∀ k, (∑ i, entry k i) = (k.val : ℚ)*size k
  intervals : ∀ (k : Fin (n+1)) (s : Fin n) (length : ℕ) (short : length < n),
    1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w →
      size k ≤ ∑ j ∈ Finset.range length, entry k (Fin.ofNat n (s.val+j))
  caps : ∀ i,
    ((∑ k, entry k i : ℚ) : ℝ) ≤ (factor : ℝ)*(w (arc i) : ℝ)

theorem RationalTable.exists_scaled {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (T : RationalTable n w factor) : Nonempty (Table n w factor) := by
  classical
  let a : ℕ := ∏ k, (T.size k).den
  let b : ℕ := ∏ e : Fin (n+1) × Fin n, (T.entry e.1 e.2).den
  let D := a*b
  have Dpos : 0 < D := mul_pos
    (Finset.prod_pos (fun k _ => Nat.pos_of_ne_zero (T.size k).den_nz))
    (Finset.prod_pos (fun k _ => Nat.pos_of_ne_zero (T.entry k.1 k.2).den_nz))
  have Dnonneg : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have sizeInt (k : Fin (n+1)) : ∃ z : ℤ, (z : ℚ) = D*T.size k :=
    scale_integer _ _ (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (T.size j).den) (Finset.mem_univ k)) b)
  have entryInt (k : Fin (n+1)) (i : Fin n) : ∃ z : ℤ, (z : ℚ) = D*T.entry k i :=
    scale_integer _ _ (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun e : Fin (n+1) × Fin n => (T.entry e.1 e.2).den) (Finset.mem_univ (k,i))) a)
  choose size sizeEq using sizeInt
  choose entry entryEq using entryInt
  have positiveSize (k : Fin (n+1)) : 0 ≤ size k := by
    exact_mod_cast (show (0 : ℚ) ≤ (size k : ℚ) by rw [sizeEq]; exact mul_nonneg Dnonneg (T.size_nonnegative k))
  have sizeNat (k : Fin (n+1)) : ((size k).toNat : ℚ) = D*T.size k := by
    exact_mod_cast (Int.toNat_of_nonneg (positiveSize k) ▸ sizeEq k)
  have sumSize : (∑ k, (size k).toNat) = D := by
    exact_mod_cast (show ((∑ k, (size k).toNat : ℕ) : ℚ) = (D : ℚ) by
      simp only [Nat.cast_sum,sizeNat,← Finset.mul_sum,T.normalized,mul_one])
  refine ⟨⟨fun k => (size k).toNat,entry,sumSize.symm ▸ Dpos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k i
    exact_mod_cast (show (0 : ℚ) ≤ (entry k i : ℚ) by rw [entryEq]; exact mul_nonneg Dnonneg (T.lower k i))
  · intro k i
    exact_mod_cast (show (entry k i : ℚ) ≤ ((size k).toNat : ℚ) by
      rw [entryEq,sizeNat]
      exact mul_le_mul_of_nonneg_left (T.upper k i) Dnonneg)
  · intro k
    exact_mod_cast (show ((∑ i, entry k i : ℤ) : ℚ) = (k.val : ℚ)*((size k).toNat : ℚ) by
      simp only [Int.cast_sum,entryEq,sizeNat,← Finset.mul_sum,T.totals]
      ring)
  · intro k s length short active
    exact_mod_cast (show ((size k).toNat : ℚ) ≤ ((∑ j ∈ Finset.range length,
        entry k (Fin.ofNat n (s.val+j)) : ℤ) : ℚ) by
      simp only [Int.cast_sum,entryEq,sizeNat,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (T.intervals k s length short active) Dnonneg)
  · intro i
    rw [sumSize]
    have mass : ((∑ k, entry k i : ℤ) : ℝ) = (D : ℝ)*((∑ k, T.entry k i : ℚ) : ℝ) := by
      have equal : ((∑ k, entry k i : ℤ) : ℚ) = (D : ℚ)*(∑ k, T.entry k i) := by
        simp only [Int.cast_sum,entryEq,Finset.mul_sum]
      exact_mod_cast equal
    rw [mass,mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.caps i) (Nat.cast_nonneg _)

theorem RationalTable.edge_rounding {n : ℕ} [NeZero n] {w : Edge n → ℝ≥0} {factor : ℕ}
    (T : RationalTable n w factor) : HasEdgeRoundingFactor (cycle n) w (factor : ℝ) := by
  obtain ⟨scaled⟩ := T.exists_scaled
  exact scaled.edge_rounding

end DirectedFlowCutGap.CycleRationalMassTable
