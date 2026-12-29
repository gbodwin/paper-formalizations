import PublicGoods.Budgets
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Counterexamples
open Economy

abbrev Three := Fin 3
def coord (j : Three) : Vec Three →L[ℝ] ℝ := ContinuousLinearMap.proj j
def W : Jet Three := fun i => (1/8 : ℝ) •
  (if i = 0 then coord 1 - coord 0 else if i = 1 then coord 0 - coord 1
   else coord 0 + coord 1 - coord 2 - coord 2)

def threeU (x : Vec Three) : Vec Three :=
  fun i => 1/2 + W i x - (1/8 : ℝ) * (1 - x 2)^2

theorem diffU (i : Three) : Differentiable ℝ (fun x => threeU x i) := by
  unfold threeU
  fun_prop

def three : Economy Three where
  u := threeU
  range := by
    intro x hx
    have h0 : ∀ i, 0 ≤ x i := hx.1
    have h1 : ∀ i, x i ≤ 1 := hx.2
    have hs := (sq_le_sq₀ (sub_nonneg.mpr (h1 2)) (zero_le_one : (0:ℝ) ≤ 1)).mpr
      (sub_le_self 1 (h0 2))
    constructor <;> intro i <;> fin_cases i <;> norm_num [threeU,W,coord] <;>
      linarith [h0 0,h0 1,h0 2,h1 0,h1 1,h1 2,sq_nonneg (1-x 2)]
  cont := (continuous_pi fun i => (diffU i).continuous).continuousOn
  ext := by
    intro x y hx hy hl i he
    have h1 : 0 ≤ 1 - x 2 := sub_nonneg.mpr (hx.2 2)
    have h2 : 0 ≤ 1 - y 2 := sub_nonneg.mpr (hy.2 2)
    have hq := (sq_le_sq₀ h2 h1).mpr (sub_le_sub_left (hl.le 2) 1)
    have hne : x 0 < y 0 ∨ x 1 < y 1 ∨ x 2 < y 2 := by
      by_contra! h
      exact hl.not_ge (fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2)
    have impl : x 2 < y 2 → (1-y 2)^2 < (1-x 2)^2 :=
      fun h => (sq_lt_sq₀ h2 h1).mpr (sub_lt_sub_left h 1)
    fin_cases i <;> norm_num [threeU,W,coord] at he ⊢ <;>
      rcases hne with h|h|h <;> first | linarith [hl.le 0,hl.le 1] |
        linarith [hl.le 0,hl.le 1,impl h]
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs h
    have hq : (1-(r*x 2+s*y 2))^2 ≤ r*(1-x 2)^2+s*(1-y 2)^2 := by
      have he : s = 1-r := by linarith
      have hh := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x 2 - y 2))
      rw [he] at hh ⊢
      linarith
    simp only [threeU,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    linarith

theorem three_jet : three.HasJet 1 W := by
  intro i
  have h : HasFDerivAt (fun x : Vec Three => x 2) (coord 2) 1 := (coord 2).hasFDerivAt
  have hh := ((W i).hasFDerivAt (x := 1) |>.const_add (1/2 : ℝ)).sub
    (((h.const_sub 1).pow 2).const_smul (1/8 : ℝ))
  simp only [Pi.one_apply,sub_self,Nat.reduceSub,pow_one,smul_zero,zero_smul,sub_zero] at hh
  exact hh

theorem three_radial : Radial W 1 := by
  intro i
  fin_cases i <;> norm_num [W,coord]

theorem three_certified : three.Certified 1 W := by
  refine (capped_local_iff ⟨zero_le_one,le_rfl⟩ three_jet diffU).mpr
    ⟨?_,fun i => (three_radial i).ge⟩
  rintro ⟨x,_,hh⟩
  have h0 := hh 0
  have h1 := hh 1
  norm_num [W,coord] at h0 h1
  linarith

theorem budget_tangent {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a : Vec ι}
    (ha : a ∈ Box) (h : E.HasJet a L) (i : ι) (q : Vec ι →L[ℝ] ℝ)
    (hq : q a = 0) (ho : ∀ x ∈ Box, q x ≤ 0 → E.u x i ≤ E.u a i)
    {y : Vec ι} (hy : y ∈ Box) (hg : 0 < L i (y-a)) : 0 < q y := by
  by_contra! hn
  apply hg.not_ge
  apply le_of_tendsto ((h i).hasLineDerivAt (y-a)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
  have hp : 0 ≤ t := (show 0 < t from ht).le
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp)
  apply sub_nonpos.mpr
  apply ho _ (segment_box ha hy hp (show t < 1 from hu).le)
  simpa [hq] using mul_nonpos_of_nonneg_of_nonpos hp hn

def lastOff : Vec Three := fun i => if i = 2 then 0 else 1

theorem three_no_budget : ¬ three.BudgetSupported 1 := by
  rintro ⟨q,hq,he,ho⟩
  have hy : lastOff ∈ Box := by
    constructor <;> intro i <;> fin_cases i <;> norm_num [lastOff]
  have pos (i : Three) := @budget_tangent _ _ three W 1 ⟨zero_le_one,le_rfl⟩ three_jet i
    (q i) (he i) (ho i)
  have h2 : 0 < q 2 lastOff := pos 2 hy (by norm_num [lastOff,W,coord])
  have nonneg (i : Three) (hi : i = 0 ∨ i = 1) : 0 ≤ q i lastOff := by
    let z : Vec Three := fun j => if j = i then 0 else 1
    have hz : z ∈ Box := by
      constructor <;> intro j <;> by_cases h : j = i <;> simp [z,h]
    have ht : 0 < W i (z-lastOff) := by
      rcases hi with rfl|rfl <;> norm_num [W,coord,z,lastOff]
    have hy' : W i (lastOff-1) = 0 := by
      rcases hi with rfl|rfl <;> norm_num [W,coord,lastOff]
    have hc : Continuous (fun t : ℝ => q i (lastOff + t • (z-lastOff))) := by fun_prop
    have hlim := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    simp only [zero_smul,add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t hp hu
    have hpos : 0 < t := hp
    apply le_of_lt (pos i (segment_box hy hz hpos.le (show t < 1 from hu).le) ?_)
    rw [add_sub_right_comm,map_add,hy',zero_add,map_smul]
    exact mul_pos hpos ht
  have hs := hq lastOff
  rw [Fin.sum_univ_three] at hs
  linarith [nonneg 0 (.inl rfl),nonneg 1 (.inr rfl)]

end PublicGoods.Counterexamples

