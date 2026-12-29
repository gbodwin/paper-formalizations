import Realize
import PathDiscrepancy.SixTen

namespace PathDiscrepancy.Grid.Dyadic.Net
variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem every (a : ℕ) (ha : 5 ≤ a) : Nonempty (Sample R (2^a)) :=
  ⟨sample R a ha⟩

theorem dyadic : DyadicSampling R := by
  intro m
  exact ⟨max m 5,le_max_left _ _,every R _ (le_max_right _ _)⟩

theorem sampling : Sampling R := by
  intro m
  obtain ⟨a,ha,h⟩ := dyadic R m
  exact ⟨2^a,ha.trans (Nat.lt_two_pow_self.le),h⟩

/-- Lemma 6.10 at each exponent a ≥ 5. Both cardinalities are n·b,
    where b is the exact binary logarithm of the unpadded graph size n. -/
theorem exact_induced (a : ℕ) (ha : 5 ≤ a) :
    let k := 2^a
    let b := 20 + k*2 + a*2
    total k = 2^b ∧ Nonempty (Induced R k b) := by
  let k := 2^a
  let b := 20 + k*2 + a*2
  have large : 32 ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have low : total k = 2^b := exact_log a
  have high : total k < 2^(b+1) := low.trans_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (Nat.lt_succ_self _))
  obtain ⟨h,P,sel⟩ := select_rows large (sample R a ha) low.ge high
  exact ⟨low,induce (by omega) h sel⟩

#print axioms every
#print axioms exact_induced
end PathDiscrepancy.Grid.Dyadic.Net
