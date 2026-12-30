import OnlineReachabilityPreservers.LateExcess

/-! Apply the ranked argument from Lemma 31 with a constant degree
allowance in place of the linear vertex term. The length cap is now
the size of the sampled vertex set. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
private theorem rank_power_factor {n d C : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (a s t : ℝ) :
    (C*n^a)^s * (n*d)^t = C^s*n^(a*s+t)*d^t := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hn.le _), Real.mul_rpow hn.le hd,
    ← Real.rpow_mul hn.le, Real.rpow_add hn]
  ring

/-- The analytic implication of Lemma 31 for sorted path lengths with the
prefix-size envelope supplied by the inductive extremal estimate. -/
theorem ranked_moment (N : ℕ) (values : ℕ → ℝ) {n d L C a b : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hL : 0 < L) (hC : 0 < C)
    (ha₀ : 1/2 ≤ a) (ha₁ : a < 3/4) (hb₀ : 1/2 < b) (hb₁ : b ≤ 1)
    (nonneg : ∀ i < N, 0 ≤ values i)
    (decreasing : ∀ i j, i ≤ j → j < N → values j ≤ values i)
    (cap : ∀ i < N, values i ≤ L)
    (total : (∑ i ∈ range N, values i) ≤ n*d)
    (prefixBounds : ∀ k ≤ N, (∑ i ∈ range k, values i) ≤
      C * max d (max (n^a*(k:ℝ)^(2-2*a)) (max (n^(2-2*b)*(k:ℝ)^b) (k:ℝ)))) :
    (∑ i ∈ range N, (values i)^2) ≤
      2*C*d*(L+n) +
      (1/(3-4*a)+1)*C^(1/(2-2*a))*n^(3/2 : ℝ)*d^((3-4*a)/(2-2*a)) +
      (1/(2*b-1)+1)*C^(1/b)*n^(1/b)*d^((2*b-1)/b) := by
  let r := 2*a-1
  let s := 1-b
  have rank_le (i : ℕ) (hi : i < N) :
      values i * ((i+1 : ℕ) : ℝ) ≤ ∑ j ∈ range (i+1), values j := calc
    _ = ∑ _ ∈ range (i+1), values i := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun j hj => decreasing j i (by have := mem_range.mp hj; omega) hi
  have ranked_total (i : ℕ) (hi : i < N) : values i ≤ n*d * ((i+1 : ℕ) : ℝ)^(-1 : ℝ) := by
    have sub : range (i+1) ⊆ range N := range_mono (by omega)
    have hs := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => nonneg j (mem_range.mp hj))
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((rank_le i hi).trans (hs.trans total))
  have ranked_terms (i : ℕ) (hi : i < N) :
      let x := ((i+1 : ℕ) : ℝ)
      values i ≤ max (C*d*x^(-1 : ℝ))
        (max (C*n^a*x^(-r)) (max (C*n^(2-2*b)*x^(-s)) C)) := by
    let x := ((i+1 : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have pp := (rank_le i hi).trans (prefixBounds (i+1) (by omega))
    have h := (le_div_iff₀ hx).mpr pp
    change values i ≤ C * max d (max (n^a*x^(2-2*a)) (max (n^(2-2*b)*x^b) x)) / x at h
    simp_rw [mul_max_of_nonneg _ _ hC.le, ← max_div_div_right hx.le] at h
    have divide (u : ℝ) : x^u / x = x^(u-1) := by rw [Real.rpow_sub hx, Real.rpow_one]
    have e₀ : C*d/x = C*d*x^(-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    have e₁ : C*(n^a*x^(2-2*a))/x = C*n^a*x^(-r) := by
      rw [← mul_assoc, mul_div_assoc, divide, show 2-2*a-1 = -r by dsimp [r]; ring]
    have e₂ : C*(n^(2-2*b)*x^b)/x = C*n^(2-2*b)*x^(-s) := by
      rw [← mul_assoc, mul_div_assoc, divide, show b-1 = -s by dsimp [s]; ring]
    simpa only [e₀, e₁, e₂, mul_div_cancel_right₀ C hx.ne'] using h
  have basic := square_sum_from_rank_bounds N values hL (mul_pos hn hd) (mul_pos hC hd)
    (mul_pos hC (Real.rpow_pos_of_pos hn _)) (mul_pos hC (Real.rpow_pos_of_pos hn _)) hC
    (show 0 ≤ r by dsimp [r]; linarith) (show r < 1/2 by dsimp [r]; linarith)
    (show 0 ≤ s by dsimp [s]; linarith) (show s < 1/2 by dsimp [s]; linarith)
    nonneg cap ranked_total ranked_terms
  have ar : 1-r = 2-2*a := by dsimp [r]; ring
  have ar2 : 1-2*r = 3-4*a := by dsimp [r]; ring
  have bs : 1-s = b := by dsimp [s]; ring
  have bs2 : 1-2*s = 2*b-1 := by dsimp [s]; ring
  have ha : (2-2*a : ℝ) ≠ 0 := by linarith
  have ae : a*(1/(2-2*a)) + (3-4*a)/(2-2*a) = 3/2 := calc
    _ = (a+(3-4*a))/(2-2*a) := by rw [mul_one_div, ← add_div]
    _ = _ := (div_eq_iff ha).mpr (by ring)
  have be : (2-2*b)*(1/b) + (2*b-1)/b = 1/b := calc
    _ = ((2-2*b)+(2*b-1))/b := by rw [mul_one_div, ← add_div]
    _ = _ := congrArg (· / b) (by ring)
  rw [ar, ar2, bs, bs2] at basic
  refine basic.trans_eq ?_
  calc
    _ = 2*L*(C*d) +
        (1/(3-4*a)+1)*((C*n^a)^(1/(2-2*a))*(n*d)^((3-4*a)/(2-2*a))) +
        (1/(2*b-1)+1)*((C*n^(2-2*b))^(1/b)*(n*d)^((2*b-1)/b)) + 2*C*(n*d) := by ring
    _ = _ := by
      rw [rank_power_factor hn hd.le hC.le, rank_power_factor hn hd.le hC.le, ae, be]
      ring

variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]

omit [LinearOrder V] [Fintype V] in
/-- The second moment from length bounds on every actual indexed subfamily. -/
theorem moment (paths : I → Finset V)
    {n d L C a b : ℝ} (hn : 0 < n) (hd : 0 < d) (hL : 0 < L) (hC : 0 < C)
    (ha₀ : 1/2 ≤ a) (ha₁ : a < 3/4) (hb₀ : 1/2 < b) (hb₁ : b ≤ 1)
    (cap : ∀ i, ((paths i).card : ℝ) ≤ L)
    (mass : (∑ i, ((paths i).card : ℝ)) ≤ n*d)
    (subfamily : ∀ J : Finset I,
      let p : ℝ := J.card
      (∑ i ∈ J, ((paths i).card : ℝ)) ≤ C * max d (max (n^a*p^(2-2*a)) (max (n^(2-2*b)*p^b) p))) :
    (∑ i, ((paths i).card : ℝ)^2) ≤
      2*C*d*(L+n) +
      (1/(3-4*a)+1)*C^(1/(2-2*a))*n^(3/2 : ℝ)*d^((3-4*a)/(2-2*a)) +
      (1/(2*b-1)+1)*C^(1/b)*n^(1/b)*d^((2*b-1)/b) := by
  let p := Fintype.card I
  obtain ⟨values, order, listed, prefixes⟩ := ranked_path_lengths paths
  obtain ⟨all, hc, sums⟩ := prefixes p le_rfl
  have heq : all = (Finset.univ : Finset I) := Finset.eq_univ_of_card _ hc
  have total : (∑ i ∈ range p, values i) = ∑ j, ((paths j).card : ℝ) := by
    simpa only [heq, id_eq] using sums id
  have bound := ranked_moment p values hn hd hL hC ha₀ ha₁ hb₀ hb₁
    (fun i hi => by obtain ⟨j, eq⟩ := listed i hi; rw [eq]; positivity) order
    (fun i hi => by obtain ⟨j, eq⟩ := listed i hi; rw [eq]; exact cap j) (total.le.trans mass) (by
      intro k hk
      obtain ⟨J, hJ, hsum⟩ := prefixes k hk
      have eq : (∑ i ∈ range k, values i) = ∑ j ∈ J, ((paths j).card : ℝ) := hsum id
      rw [eq]
      simpa only [hJ] using subfamily J)
  rw [sums (· ^ 2), heq] at bound
  exact bound

end OnlineReachabilityPreservers.Late
