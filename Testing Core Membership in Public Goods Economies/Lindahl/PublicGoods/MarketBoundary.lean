import PublicGoods.Orthant
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Market.Example
open Economy Counterexamples
abbrev V := Vec Bool

def U (x : V) (i : Bool) := (1/7:ℝ) * (3 + 4*x (!i) - x i - (x i)^2)
def proj (i : Bool) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
def J (x : V) (i : Bool) : V →L[ℝ] ℝ :=
  (1/7:ℝ) • ((4:ℝ) • proj (!i) - proj i - (2 * x i) • proj i)

theorem derivative (x : V) (i : Bool) : HasFDerivAt (fun y => U y i) (J x i) x := by
  have h (j : Bool) : HasFDerivAt (fun x : V => x j) (proj j) x := (proj j).hasFDerivAt
  have ht := (((((h (!i)).const_mul 4).const_add 3).sub (h i)).sub ((h i).pow 2)).const_mul (1/7:ℝ)
  simpa only [J,U,Nat.reduceSub,pow_one,two_smul,two_mul,Pi.sub_apply] using ht

theorem continuous_derivative (i : Bool) : Continuous (fun x => J x i) := by
  unfold J
  fun_prop

theorem concavity (D : Set V) (hc : Convex ℝ D) (i : Bool) :
    ConcaveOn ℝ D (fun x => U x i) := by
  refine ⟨hc,?_⟩
  intro x _ y _ r s hr hs he
  have hsq : (r*x i+s*y i)^2 ≤ r*(x i)^2+s*(y i)^2 := by
    have eq : s = 1-r := by linarith
    rw [eq] at hs ⊢
    nlinarith [mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x i-y i))]
  simp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith

def game : Economy Bool where
  u := U
  range := by
    intro x hx
    have h (j : Bool) : 0 ≤ x j := hx.1 j
    have ht (j : Bool) : x j ≤ 1 := hx.2 j
    constructor <;> intro i <;> simp only [U,Pi.zero_apply,Pi.one_apply] <;>
      nlinarith [h i,h (!i),ht i,ht (!i),sq_nonneg (x i)]
  cont := (continuous_pi fun i => show Continuous (fun x => U x i) by unfold U; fun_prop).continuousOn
  ext := by
    intro x y _ _ hl i he
    have ht : x (!i) < y (!i) := by
      refine lt_of_le_of_ne (hl.le _) (fun h => hl.ne ?_)
      ext j
      cases i <;> cases j <;> first | exact he | exact h
    simp only [U,he]
    linarith
  conc := concavity Box (convex_Icc 0 1)

theorem smooth : game.Smooth := fun i x => (derivative x i).differentiableAt

theorem costly {x : V} (hx : x ∈ Orthant Bool) (i : Bool) :
    J x i (vertex i) < 0 ∧ J x i (vertex (!i)) = 4/7 := by
  have hi : 0 ≤ x i := hx i
  cases i <;> norm_num [J,proj,vertex] <;> linarith

theorem bounded_scaling {x : V} (hx : x ∈ Orthant Bool) {s : ℝ} (hs : 1 < s)
    (hg : ∀ i, U x i < U (s • x) i) (j : Bool) : x j < 3/2 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have h := hg i
  simp only [U,Pi.smul_apply,smul_eq_mul] at h
  apply lt_of_le_of_lt (hi j (Finset.mem_univ _))
  by_contra! hb
  have hp := hi (!i) (Finset.mem_univ _)
  have hns : 0 ≤ x i := hx i
  have he : 4*x (!i) - x i - (s+1)*(x i)^2 ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (x i))]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.le) he]

theorem capped_market : Lindahl Box U 1 := by
  rw [tax_iff_posted]
  let P : Bool → Bool → ℝ := fun i j => if i = j then -1 else 1
  refine ⟨⟨zero_le_one,le_rfl⟩,P,fun j => ?_,fun i => ⟨?_,fun x hx hb => ?_⟩⟩
  · cases j <;> norm_num [P,Fintype.sum_bool]
  · cases i <;> norm_num [P,Fintype.sum_bool]
  have he : x (!i) ≤ x i := by
    cases i <;> norm_num [P,Fintype.sum_bool] at hb ⊢ <;> linarith
  have hu : x i ≤ 1 := hx.2 i
  simp only [U,Pi.one_apply]
  nlinarith [sq_nonneg (1-x i)]

theorem cap_violates_radial : ¬ Radial (J 1) 1 := by
  intro h
  have := h true
  norm_num [J,proj] at this

theorem origin_not_market : Radial (J 0) 0 ∧ ¬ Lindahl Box U 0 := by
  refine ⟨fun _ => map_zero _,fun h => ?_⟩
  have hb := (tax_iff_budget (E := game) zero_box).mp h
  apply budget_weak hb 1 ⟨zero_le_one,le_rfl⟩
  intro i
  norm_num [game,U]

theorem orthant_not_market : ¬ Lindahl (Orthant Bool) U 1 := by
  rw [tax_iff_posted]
  rintro ⟨_,P,hp,ho⟩
  have h0 : ∀ i, row P i 1 ≤ 0 := fun i => by rw [row_eval]; exact (ho i).1
  let y : V := (3/2:ℝ) • (1:V)
  have hb : row P true y ≤ 0 := by
    unfold y
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h0 true)
  have ht := (ho true).2 y (by intro i; norm_num [y]) (by rwa [← row_eval])
  norm_num [U,y] at ht

theorem certified_without_tax :
    three.Certified 1 W ∧ Radial W 1 ∧ ¬ Lindahl Box three.u 1 :=
  ⟨three_certified,three_radial,fun h =>
    three_no_budget ((tax_iff_budget (E := three) ⟨zero_le_one,le_rfl⟩).mp h)⟩
end PublicGoods.Market.Example
