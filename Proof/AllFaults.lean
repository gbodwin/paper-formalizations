import OneFault

/-! Use denominator two at f=1. Keep the original comparison and vote budgets. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners Polynomial CorrectedRuntime RationalDistance Hosts
variable {n f k s : ℕ} {eps eta : ℚ} {xs : List (Row n)}

def repaired (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) : Job n :=
  job (producers n) xs (2*f+extra eta f) (max 2 f) (extra eta f+1) k s eps eta

theorem unchanged_two (hf : 2 ≤ f) :
    repaired xs f k s eps 0 = algorithmTwo xs f k s eps := by
  simp [repaired,max_eq_right hf,extra,algorithmTwo,two]

theorem unchanged_three (hf : 2 ≤ f) :
    repaired xs f k s eps eta = algorithmThree xs f k s eps eta := by
  simp [repaired,max_eq_right hf,algorithmThree,three]

theorem repaired_storage (hv : Valid xs) (hf : 0 < f) :
    Storage xs (2*f+extra eta f) f k s eps eta (repaired xs f k s eps eta) := by
  obtain ⟨he,hf',hk,hε,hη⟩ := precision_fits xs f k s eps eta
  refine ⟨he,budget_fit hf' he.1 hη,address_bound _ _ _ _,
    width_addresses _ _,?_,distance_storage hv he hk hε,?_⟩
  · unfold repaired job
    split
    · exact he.1
    · rename_i hn
      dsimp only
      rw [active_eq]
      exact (tape_capacity xs _ _ (inputBits xs f k eps eta) (max 2 f) s (by omega) (by omega)).1
  · intro hn
    exact ⟨SeedMatrix.Meter.address_fit _ _ _,(SeedMatrix.Meter.seed_width _ _ _).2.2,
      SeedMatrix.Meter.purchase_registers hv (by omega),Pack.Meter.fits _ _,
      (Pack.Meter.packing_registers _ _).2⟩

theorem size_adjust (hf : 0 < f) :
    size xs (max 2 f) k s eps eta ≤ size xs f k s eps eta + 1 := by
  rcases (show f=1 ∨ 2≤f by omega) with rfl|h
  · rw [max_eq_left (by decide : 1 ≤ 2)]
    unfold size inputBits
    have h1 : digits 1=1 := by decide
    have h2 : digits 2=2 := by decide
    omega
  · rw [max_eq_right h]
    omega

theorem cost_mono (r : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : r.eval a ≤ r.eval b := by
  rw [eval_eq_sum,eval_eq_sum]
  unfold Polynomial.sum
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

theorem repaired_bits :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps eta : ℚ), 0 < f → 0 < k → 0 < eps →
        ∀ L : ℝ, 2+256*((max 2 f : ℕ):ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/
          (extra eta f+1:ℕ) ≤ L →
        BitVerified xs (2*f+extra eta f) f k s eps L
          (p.eval (size xs f k s eps eta)) (repaired xs f k s eps eta) := by
  obtain ⟨cost,p,hP,hcost⟩ := assembled_polynomial SeedMatrix.Meter.polynomial_seed
  obtain ⟨r,hr⟩ := uniform_overhead
  refine ⟨p+r.comp (X+C 1),?_⟩
  intro n xs hv f k s eps eta hf hk heps L hL
  apply Verified.bits
  refine Verified.widen (c:=cost n xs (2*f+extra eta f) + overhead xs (max 2 f) k s eps eta) ?_ ?_
  · rcases (show f=1 ∨ 2≤f by omega) with rfl|hf2
    · exact one_job_verified (hP n) xs hv _ 2 (extra eta 1+1) k s eps eta (by omega)
        (by decide) (by omega) (by omega) hk heps L hL
    · unfold repaired
      rw [max_eq_right hf2] at hL ⊢
      exact job_verified (hP n) xs hv _ f (extra eta f+1) k s eps eta (by omega)
        hf2 (by omega) hk heps L hL
  · rw [eval_add,eval_comp,eval_add,eval_X,eval_C]
    exact Nat.add_le_add (hcost n xs _ f k s eps eta hv)
      ((hr n xs (max 2 f) k s eps eta).trans (cost_mono r (size_adjust hf)))

def factor (f : ℕ) : ℝ := if f = 1 then 512 else 256

theorem factor_pos : 0 < factor f := by unfold factor; split <;> norm_num

theorem factor_eq (hf : 0 < f) : 256*((max 2 f : ℕ):ℝ) = factor f * (f:ℝ) := by
  by_cases h : f = 1
  · subst f
    norm_num [factor]
  · simp [factor,h,max_eq_right (show 2 ≤ f by omega)]

theorem theorem13_all_positive :
    ∃ p : Polynomial ℕ, ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ) (eps : ℚ), 0 < f → 0 < k → 0 < eps →
        let L := extremalLightness n ((1+(eps:ℝ))*(2*k))
        let U := 9+2048/(eps:ℝ)*(n:ℝ)^((k:ℝ)⁻¹)
        let A := repaired xs f k s eps 0
        (Storage xs (2*f) f k s eps 0 A ∧
          BitVerified xs (2*f) f k s eps
            (min (2+factor f*(f:ℝ)*L) (2+factor f*(f:ℝ)*U))
            (p.eval (size xs f k s eps 0)) A) ∧
        ∀ eta : ℚ, 0 < eta →
          let q := ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊
          let B := repaired xs f k s eps eta
          Storage xs q f k s eps eta B ∧
          BitVerified xs q f k s eps
            (min (2+factor f*L/(eta:ℝ)) (2+factor f*U/(eta:ℝ)))
            (p.eval (size xs f k s eps eta)) B := by
  obtain ⟨p,hp⟩ := repaired_bits
  refine ⟨p,?_⟩
  intro n xs hv f k s eps hf hk he L U A
  have hLU : L ≤ U := rational_envelope n he hk
  have hL : 0 ≤ L := extremalLightness_nonneg n (threshold he hk).2
  have hc : 0 < factor f := factor_pos
  constructor
  · have h : 2+factor f*(f:ℝ)*L ≤ 2+factor f*(f:ℝ)*U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hLU (by positivity))
    rw [min_eq_left h]
    have hb : 2*f+extra 0 f = 2*f := by simp [extra]
    have hs := repaired_storage (eta:=0) (s:=s) (k:=k) (eps:=eps) hv hf
    have ha := hp n xs hv f k s eps 0 hf hk he
    rw [hb] at hs ha
    refine ⟨hs,ha _ ?_⟩
    rw [factor_eq hf]
    simp [extra,L]
  · intro eta heta q B
    have hr : 0 < (eta:ℝ) := by exact_mod_cast heta
    have h : 2+factor f*L/(eta:ℝ) ≤ 2+factor f*U/(eta:ℝ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLU hc.le) hr.le)
    have hq : q = 2*f+extra eta f := (budget_eq heta f).symm
    rw [min_eq_left h,hq]
    refine ⟨repaired_storage hv hf,hp n xs hv f k s eps eta hf hk he _ ?_⟩
    rw [factor_eq hf,extra_eq]
    apply add_le_add le_rfl
    apply (div_le_div_iff₀ (by positivity) hr).mpr
    have hg : (eta:ℝ)*f ≤ ((⌊(eta:ℝ)*f⌋₊+1:ℕ):ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc
      _ = factor f*L*((eta:ℝ)*f) := by dsimp [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

end LightEFTSpanners.Raw.Binary
