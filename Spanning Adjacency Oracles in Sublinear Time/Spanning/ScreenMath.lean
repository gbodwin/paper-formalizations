import Spanning.ScreenCal

namespace Spanning.Screen
open Scan Color Multi
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n : ℕ} {b D r T δ s : K}

/-- The two possible returns use the same original edge allowance. -/
theorem input_cap (I : Input n) :
    (I.graph.card:K) ≤ (n:K)^2 := by
  have c := Finset.card_le_univ I.graph
  rw [Fintype.card_prod,Fintype.card_fin] at c
  simpa [sq] using (Nat.cast_le (α := K)).mpr c

theorem min_cap (I : Input n) (hn : 2 ≤ n) :
    minDegree I.graph hn ≤ n := by
  let v : Vertex n := ⟨0,by omega⟩
  apply (min_lower I.graph hn v).trans
  exact (Finset.card_le_univ (nb I.graph v)).trans_eq (Fintype.card_fin n)

theorem below_average (I : Input n) (hn : 2 ≤ n)
    (avg : (volume I.graph:K) = n*D) : (minDegree I.graph hn:K) ≤ D := by
  apply le_of_mul_le_mul_left _ (show (0:K) < n from Nat.cast_pos.mpr (by omega))
  rw [← avg,← Nat.cast_mul]
  exact Nat.cast_le.mpr (min_volume _ hn)

theorem cube_gap (bp : 1 ≤ b) (be : b^3 = (n:K)) :
    b ≤ n ∧ b^2 ≤ n := by
  rw [← be]
  constructor <;> nlinarith [sq_nonneg (b-1),mul_nonneg (sq_nonneg b) (sub_nonneg.mpr bp)]

theorem threshold (rp : 0 < r) (ru : r ≤ 1) (nr : 1 ≤ (n:K)*r)
    (bp : 1 ≤ b) (be : b^3 = (n:K)) :
    let t := max b (1/r)
    1 ≤ t ∧ t ≤ n ∧ t^2*r ≤ n := by
  intro t
  have c := cube_gap bp be
  have u := (div_le_iff₀ rp).mpr nr
  refine ⟨bp.trans (le_max_left ..),max_le c.1 u,?_⟩
  unfold t
  rcases le_total (1/r) b with h|h
  · rw [max_eq_left h]
    exact (mul_le_of_le_one_right (sq_nonneg _) ru).trans c.2
  · rw [max_eq_right h,sq,mul_assoc,div_mul_cancel₀ _ rp.ne',mul_one]
    exact u

theorem whole_small (I : Input n) (rp : 0 < r) (dp : 0 < δ) (c : δ ≤ n)
    (nr : (n:K)*r ≤ 1) : (I.graph.card:K) ≤ (n:K)^2/(r*δ) := by
  apply (input_cap I).trans
  apply (le_div_iff₀ (mul_pos rp dp)).mpr
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right c rp.le).trans nr

theorem whole_sparse (I : Input n) (avg : (volume I.graph:K) = n*D)
    (rp : 0 < r) (dp : 0 < δ) (dt : δ ≤ T) (h : D ≤ T) (m : T^2*r ≤ n) :
    (I.graph.card:K) ≤ (n:K)^2/(r*δ) := by
  have v := (Nat.cast_le (α := K)).mpr (edges_le I.graph)
  rw [avg] at v
  apply (le_div_iff₀ (mul_pos rp dp)).mpr
  have u := mul_le_mul_of_nonneg_right (mul_le_mul h dt dp.le (dp.le.trans dt)) rp.le
  rw [← sq] at u
  have z := mul_le_mul_of_nonneg_left (u.trans m) (Nat.cast_nonneg n)
  linarith only [z,mul_le_mul_of_nonneg_right v (mul_pos rp dp).le]

theorem dense_charge (bp : 1 ≤ T) (dp : 0 < δ) (dd : δ ≤ 1024*D)
    (sp : 0 ≤ s) (root : s^2 = D) (h : T ≤ 1024*D) :
    1 ≤ 1024*min (D/δ) s := by
  have a : 1 ≤ 1024*(D/δ) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ dp).mpr (by simpa using dd)
  have c : 1 ≤ 1024*s := by
    by_contra! w
    nlinarith [mul_nonneg sp (sub_nonneg.mpr w.le)]
  rcases le_total (D/δ) s with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

end Spanning.Screen
