import OnlineReachabilityPreservers.LateMean
import OnlineReachabilityPreservers.LateResidual

/-! Bound off-base tuples with a later first branch. The payment for
the exceptional incidences is independent of the branching window. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

set_option maxHeartbeats 700000 in
/-- The off-base average bounded using the uniform degree and length caps. -/
theorem cap_mean {C a b : ℝ} (hC : 1 ≤ C) (ha₀ : 7/10 ≤ a)
    (ha₁ : a < 3/4) (hb₀ : 2/3 ≤ b) (hb₁ : b ≤ 3/4) :
    ∃ A > 0, ∀ {V I : Type*} [LinearOrder V] [LinearOrder I] [Fintype V] [Fintype I]
      {paths : I → List V}, (∀ i, (paths i).Nodup) → HalfBridgeFree (SourceAudit.BeforeIn paths) 4 →
      (∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y) →
      ∀ (L D h : ℕ),
      0 < Fintype.card I → 0 < h → h ≤ L → h ≤ D →
      Fintype.card V*D ≤ 4*Fintype.card I*L →
      (∀ i, (paths i).length ≤ L) →
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D) → ListInducedSizeBound paths C a b →
      let ℓ : ℝ := L
      let d : ℝ := D
      let u : ℝ := h
      uniformMean (fun base => ((off paths base h).card:ℝ)) ≤
        A*(ℓ^2*d^2 +
          ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*u^((2*b+1)/(2*b)) +
          ℓ^(1/b)*d^2*u^((4*b-2*b^2-1)/b^2)) := by

  have hc := zero_lt_one.trans_le hC
  obtain ⟨K,hK,bound⟩ := residual hC ha₀ ha₁ hb₀ hb₁
  refine ⟨4*K+8*C,by positivity,?_⟩
  intro V I _ _ _ _ paths simple free unique L D h hp hh hL hD ratio lengths degree prior
  dsimp only
  have hd := hh.trans_le hD
  choose g sub cost moment using fun (base : I) (j : ℕ) =>
    sample simple (listDegreeBucket paths base h j) D hd hc (by linarith) ha₁
      (by linarith) (by linarith) degree prior
  let P (j : ℕ) (i : I) := (listDegreeBucket paths i h j).card
  let R (j : ℕ) := uniformMean (fun base => ∑ i, (g base j i:ℝ)^2)
  let Q := uniformMean (fun base => ∑ i, (volume (g base) D i:ℝ)^2)
  have total := mean_cost g D (fun base => ((off paths base h).card:ℝ))
    (8*C*(L:ℝ)^2*(D:ℝ)^2) hp (fun base =>
      payment free unique degree base (lengths base) hD hd (g base) hc.le (cost base))
  have second := bound (Fintype.card V) L D h hp hh hL hD ratio P R Q
    (div_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))) (Nat.cast_nonneg _))
    (fun j i => listDegreeBucket_size_cap paths i h j L D (by
      rw [List.toFinset_card_of_nodup (simple i)]
      exact lengths i) degree)
    (fun j big => lemma34_list_mean_bucket_size simple unique h j D hp hc big
      (by linarith) (by linarith) degree prior) (by
      intro j
      apply mean_moment g P
      intro base
      exact (moment base j).trans_eq (by dsimp only [P]; ring)) (triangle g D)
  refine total.trans ((add_le_add (mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ) ≤ 4)) le_rfl).trans ?_)
  have pay_rest {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
      4*(K*(x+y+z))+8*C*x ≤ (4*K+8*C)*(x+y+z) := by
    nlinarith only [mul_nonneg hc.le hy,mul_nonneg hc.le hz]
  rw [mul_assoc (8*C)]
  exact pay_rest (by positivity) (by positivity)

private theorem cap_rpow_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (cap : x ≤ 4*y) : x^r ≤ 16*y^r := calc
  _ ≤ (4*y)^r := Real.rpow_le_rpow hx cap hr
  _ = (4:ℝ)^r*y^r := Real.mul_rpow (by norm_num) hy
  _ ≤ _ := by
    have h : (4:ℝ)^r ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr').trans_eq (by norm_num [Real.rpow_two])
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy _)

set_option maxHeartbeats 500000 in
/-- Normalize the off-base bound from uniform caps to averages. -/
theorem average_from_caps {a b K Q : ℝ} (ha₀ : 7/10 ≤ a)
    (ha₁ : a < 3/4) (hb₀ : 2/3 ≤ b) (hK : 0 ≤ K)
    {n p M L D h : ℕ} (hn : 0 < n) (hp : 0 < p) (hm : 0 < M)
    (Lcap : L*p ≤ 4*M) (Dcap : D*n ≤ 4*M)
    (stage : Q ≤ K*((L:ℝ)^2*(D:ℝ)^2 +
      (L:ℝ)^(3/2:ℝ)*(D:ℝ)^(3/2+(3-4*a)/(2-2*a))*(h:ℝ)^((2*b+1)/(2*b)) +
      (L:ℝ)^(1/b)*(D:ℝ)^2*(h:ℝ)^((4*b-2*b^2-1)/b^2))) :
    let ℓ : ℝ := (M:ℝ)/p
    let d : ℝ := (M:ℝ)/n
    let u : ℝ := h
    Q ≤ 256*K*(ℓ^2*d^2 +
      ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*u^((2*b+1)/(2*b)) +
      ℓ^(1/b)*d^2*u^((4*b-2*b^2-1)/b^2)) := by
  let ℓ : ℝ := (M:ℝ)/p
  let d : ℝ := (M:ℝ)/n
  let u : ℝ := h
  let γ := (3-4*a)/(2-2*a)
  let r := 3/2+γ
  let s := (2*b+1)/(2*b)
  let w := (4*b-2*b^2-1)/b^2
  have ppos : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have mpos : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have ℓp : 0 < ℓ := div_pos mpos ppos
  have dp : 0 < d := div_pos mpos npos
  have Lcap' : (L:ℝ) ≤ 4*ℓ := by
    change (L:ℝ) ≤ 4*((M:ℝ)/p)
    rw [← mul_div_assoc, le_div_iff₀ ppos]
    exact_mod_cast Lcap
  have Dcap' : (D:ℝ) ≤ 4*d := by
    change (D:ℝ) ≤ 4*((M:ℝ)/n)
    rw [← mul_div_assoc, le_div_iff₀ npos]
    exact_mod_cast Dcap
  have gden : 0 < 2-2*a := by linarith
  have g0 : 0 ≤ γ := div_nonneg (by linarith) gden.le
  have g1 : γ ≤ 1/2 := (div_le_iff₀ gden).mpr (by linarith)
  have r0 : 0 ≤ r := by dsimp only [r]; linarith
  have r1 : r ≤ 2 := by dsimp only [r]; linarith
  have bp : 0 < b := by linarith
  have ib0 := (one_div_pos.mpr bp).le
  have ib1 : 1/b ≤ 2 := (div_le_iff₀ bp).mpr (by linarith)
  have lift {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2) :
      (L:ℝ)^a*(D:ℝ)^b*u^t ≤ 256*(ℓ^a*d^b*u^t) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (cap_rpow_le (Nat.cast_nonneg L) ℓp.le ha ha' Lcap')
        (cap_rpow_le (Nat.cast_nonneg D) dp.le hb hb' Dcap')
        (Real.rpow_nonneg (Nat.cast_nonneg D) _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ℓp.le _)))
      (Real.rpow_nonneg (Nat.cast_nonneg h) _)).trans_eq (by ring)
  have h₁ : (L:ℝ)^2*(D:ℝ)^2 ≤ 256*(ℓ^2*d^2) := by
    simpa only [Real.rpow_two, Real.rpow_zero, mul_one] using
      lift (a := 2) (b := 2) (t := 0) (by norm_num) le_rfl (by norm_num) le_rfl
  have h₂ : (L:ℝ)^(3/2:ℝ)*(D:ℝ)^r*u^s ≤ 256*(ℓ^(3/2:ℝ)*d^r*u^s) :=
    lift (by norm_num) (by norm_num) r0 r1
  have h₃ : (L:ℝ)^(1/b)*(D:ℝ)^2*u^w ≤ 256*(ℓ^(1/b)*d^2*u^w) := by
    simpa only [Real.rpow_two] using lift (a := 1/b) (b := 2) (t := w) ib0 ib1 (by norm_num) le_rfl
  exact stage.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hK).trans_eq (by ring))

/-- The off-base estimate in terms of the actual incidence averages. -/
theorem expectation {C a b : ℝ} (hC : 1 ≤ C) (ha₀ : 7/10 ≤ a)
    (ha₁ : a < 3/4) (hb₀ : 2/3 ≤ b) (hb₁ : b ≤ 3/4) :
    ∃ A > 0, ∀ {V I : Type*} [LinearOrder V] [LinearOrder I] [Fintype V] [Fintype I]
      {paths : I → List V}, (∀ i, (paths i).Nodup) → HalfBridgeFree (SourceAudit.BeforeIn paths) 4 →
      (∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y) →
      ∀ (L D h : ℕ),
      0 < Fintype.card V → 0 < Fintype.card I → 0 < h → h ≤ L → h ≤ D →
      (∀ i, (paths i).length ≤ L) →
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D) → ListInducedSizeBound paths C a b →
      let n := Fintype.card V
      let p := Fintype.card I
      let M := ∑ i, (paths i).length
      0 < M → L*p ≤ 4*M → D*n ≤ 4*M →
      let ℓ : ℝ := (M:ℝ)/p
      let d : ℝ := (M:ℝ)/n
      let u : ℝ := h
      uniformMean (fun base => ((off paths base h).card:ℝ)) ≤
        A*(ℓ^2*d^2 +
          ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*u^((2*b+1)/(2*b)) +
          ℓ^(1/b)*d^2*u^((4*b-2*b^2-1)/b^2)) := by
  obtain ⟨K, hK, bound⟩ := cap_mean hC ha₀ ha₁ hb₀ hb₁
  refine ⟨256*K, by positivity, ?_⟩
  intro V I _ _ _ _ paths simple free unique L D h hn hp hh hL hD length degree input
  dsimp only
  let n := Fintype.card V
  let p := Fintype.card I
  let M := ∑ i, (paths i).length
  intro hm Lcap Dcap
  have ratio : n*D ≤ 4*p*L := calc
    _ ≤ 4*M := (Nat.mul_comm n D).le.trans Dcap
    _ ≤ 4*(p*L) := Nat.mul_le_mul_left _ (by
      calc
        M ≤ ∑ _ : I, L := sum_le_sum (fun i _ => length i)
        _ = _ := by simp [p])
    _ = _ := by ring
  exact average_from_caps ha₀ ha₁ hb₀ hK.le hn hp hm Lcap Dcap
    (bound simple free unique L D h hp hh hL hD ratio length degree input)

end OnlineReachabilityPreservers.Late
