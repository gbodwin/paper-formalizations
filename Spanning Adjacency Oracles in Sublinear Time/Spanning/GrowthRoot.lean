import Spanning.GrowthPrices

namespace Spanning.Stage
open Multi Color GeneralRead Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ceiling_bound (hn : 2 ≤ n) (m : Mode) {r : K} (p : 1 ≤ r)
    (e : r^degreePower m = n) : (base m n:K) ≤ 2*r := by
  have a := base_spec m hn
  have h : ((base m n-1:ℕ):K)^degreePower m < r^degreePower m := by
    rw [e]
    exact_mod_cast a.2.1
  have u : ((base m n-1:ℕ):K) < r := by
    by_contra! bad
    exact (not_le_of_gt h) (pow_le_pow_left₀ (zero_le_one.trans p) bad _)
  rw [Nat.cast_sub a.1,Nat.cast_one] at u
  linarith

def AtScale (I : Input n) (hn : 2 ≤ n) (m : Mode) (t e q : ℕ)
    (s r : K) (z : Seeds I m (base m n)) :=
  let x := loop I hn m (base m n) z
  (x.steps:K) ≤ t*n*s ∧ ∃ H, Checks m I x.val H ∧ Spanner I.graph H m.stretch ∧
    (H.card:K) ≤ e*n*r ∧
    ∀ u v, (edgeOnly m x.val u v).steps ≤ q ∧ (full m x.val I u v).steps ≤ q

theorem family_scale :
    ∃ t e q, Poly t ∧ Poly e ∧ Poly q ∧ ∀ (n : ℕ) (I : Input n) (hn : 2 ≤ n)
      (m : Mode) (s r : K), 1 ≤ s → s^2 = n → 1 ≤ r → r^degreePower m = n →
      rare (n^92) (AtScale I hn m (t n) (e n) (q n) s r) := by
  refine ⟨_,_,_,(constant 2).mul general_poly,(constant 2).mul size_poly,query_poly,?_⟩
  intro n I hn m s r ps es pr er
  apply (fast I hn m).weaken
  intro z ok
  obtain ⟨time,H,reads,stretch,count⟩ := ok
  refine ⟨?_,H,reads,stretch,?_,?_⟩
  · apply (Nat.cast_le (α := K) |>.mpr time).trans
    push_cast
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ceiling_bound hn .three ps es) (Nat.cast_nonneg n))
      (Nat.cast_nonneg (multiplier (Nat.clog 2 n)))).trans_eq (by ring)
  · apply (Nat.cast_le (α := K) |>.mpr count).trans
    push_cast
    exact (mul_le_mul_of_nonneg_left (ceiling_bound hn m pr er)
      (mul_nonneg (Nat.cast_nonneg (Scan.coefficient n)) (Nat.cast_nonneg n))).trans_eq (by ring)
  · intro u v
    obtain ⟨_,_,a,b⟩ := reads.2 u v
    exact ⟨a.trans (Nat.le_add_right _ _),b.le.trans (Nat.add_le_add_right a 2)⟩

end Spanning.Stage
