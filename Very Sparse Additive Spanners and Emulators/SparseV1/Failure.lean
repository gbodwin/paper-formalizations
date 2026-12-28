import SparseV1.Run
import SparseV1.Tradeoffs

namespace SparseV1.Rail
open Filter
open scoped Topology

theorem dominates (C k N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ C * t^k < 2^t := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have hv := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / ((C:ℝ)+1) by positivity))
  obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop N).and hv).exists
  have h' : (t:ℝ)^k / 2^t < 1 / ((C:ℝ)+1) := hh
  have h'' := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^t)
    (by positivity : (0:ℝ)<(C:ℝ)+1)).mp h'
  refine ⟨t,ht,?_⟩
  have hh' : (C:ℝ)*t^k < 2^t := by linarith [show (0:ℝ) ≤ (t:ℝ)^k by positivity]
  exact_mod_cast hh'

noncomputable def mu (p : ℕ) (ε : ℝ) : ℝ := if p=5 then 1/6-5*ε/6 else 1/3-4*ε/3
noncomputable def delta (p : ℕ) (ε : ℝ) : ℝ := if p=5 then 1/3-2*ε/3 else 2/3-5*ε/3

/-- p=5 selects the emulator endpoint and p=4 the spanner endpoint.
The run uses exact powers, with no rounding convention. -/
theorem parameters {p q : ℕ} (hp : p=5 ∨ p=4)  :
    let ε := (1:ℝ)/p
    let n := ((q^p : ℕ) : ℝ)
    n^ε = q ∧ n^(mu p ε) = 1 ∧ n^(delta p ε) = q := by
  dsimp only
  have h : ((q^p : ℕ) : ℝ) ^ ((1:ℝ)/p) = q := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
    have hne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [mul_one_div_cancel hne,Real.rpow_one]
  have hm : mu p ((1:ℝ)/p) = 0 := by rcases hp with rfl|rfl <;> norm_num [mu]
  have hd : delta p ((1:ℝ)/p) = (1:ℝ)/p := by rcases hp with rfl|rfl <;> norm_num [delta]
  rw [hm,hd,Real.rpow_zero,h];simp

theorem family (p : ℕ) (hp : p=5 ∨ p=4) (C k N : ℕ) :
    ∃ (q B : ℕ) (hq : 5 ≤ q), B*q = q^p ∧ N ≤ B*q ∧
      EmptyRun B q hq ∧ Loss B q hq ∧
      C*(scale (B*q))^k*q < B-1 ∧ C*(scale (B*q))^k < B-1 := by
  obtain ⟨t,ht,hbig⟩ := dominates (C*6^k) k (N+5)
  let q := 2^t
  let B := q^(p-1)
  have htq : t < q := Nat.lt_two_pow_self
  have hq : 5 ≤ q := by omega
  have hb : q^3 ≤ B := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ p-1)
  have hn : 1 ≤ B := (show 0 < q^3 by positivity).trans_le hb
  have he : B*q = q^p := by unfold B;rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hs : scale (B*q) ≤ 6*t := by
    rw [scale,he]
    unfold q
    rw [← pow_mul,Nat.log_pow (by decide)]
    rcases hp with rfl|rfl <;> omega
  have hsmall : C*(scale (B*q))^k < q := by
    apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs k)).trans_lt
    rw [mul_pow,← mul_assoc];exact hbig
  have hsq : q*q < B-1 := by
    have hpos : 1 ≤ q*q := Nat.mul_pos (by omega) (by omega)
    have h3 : 5*(q*q) ≤ q^3 := by
      rw [show q^3 = q*(q*q) by ring]
      exact Nat.mul_le_mul_right _ hq
    omega
  have hl := (Nat.mul_le_mul_right q hsmall.le).trans_lt hsq
  exact ⟨q,B,hq,he,le_trans (by omega : N ≤ q) (Nat.le_mul_of_pos_left q hn),
    run hq B,loss hq hn,hl,(Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans_lt hl⟩
end SparseV1.Rail
