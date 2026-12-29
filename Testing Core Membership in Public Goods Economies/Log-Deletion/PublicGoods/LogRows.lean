import PublicGoods.Tester
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] {x z y : Vec ι} {d : ℝ}
def window (ι : Type) (d : ℝ) : Set (Vec ι) := Icc (fun _ => log d) 0
def row (x : Vec ι) (d : ℝ) (z : Vec ι) (i : ι) : Vec ι :=
  fun j => x j * (1-d*exp (z j-z i))
def pay (E : Economy ι) (x : Vec ι) (d : ℝ) (z : Vec ι) : Vec ι :=
  fun i => E.u (row x d z i) i - E.u x i

omit [Fintype ι] in
theorem levels (hd : 0 < d) (hz : z ∈ window ι d) (i : ι) :
    d ≤ exp (z i) ∧ exp (z i) ≤ 1 :=
  ⟨(exp_log hd).ge.trans (exp_le_exp.mpr (hz.1 i)),exp_le_one_iff.mpr (hz.2 i)⟩

omit [Fintype ι] in
theorem row_le (hx : x ∈ Box) (hd : 0 < d) (hz : z ∈ window ι d) (i : ι) :
    row x d z i ∈ Icc 0 x := by
  constructor <;> intro j
  · have h : d*exp (z j-z i) ≤ 1 := by
      rw [exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),one_mul]
      exact (mul_le_of_le_one_right hd.le (levels hd hz j).2).trans (levels hd hz i).1
    exact mul_nonneg (hx.1 j) (sub_nonneg.mpr h)
  exact mul_le_of_le_one_right (hx.1 j) (sub_le_self _ (mul_pos hd (exp_pos _)).le)

omit [Fintype ι] in
theorem row_box (hx : x ∈ Box) (hd : 0 < d) (hz : z ∈ window ι d) (i : ι) :
    row x d z i ∈ Box :=
  Icc_subset_Icc le_rfl hx.2 (row_le hx hd hz i)

theorem pay_cont (E : Economy ι) (hx : x ∈ Box) (hd : 0 < d) (i : ι) :
    ContinuousOn (fun y => pay E x d y i) (window ι d) := by
  have hc : Continuous (fun y => row x d y i) := by
    apply continuous_pi;intro j;unfold row;fun_prop
  exact ((continuous_apply i).comp_continuousOn
    (E.cont.comp hc.continuousOn (fun _ hy => row_box hx hd hy i))).sub continuousOn_const

theorem pay_concave (E : Economy ι) (hx : x ∈ Box) (hd : 0 < d) (i : ι) :
    ConcaveOn ℝ (window ι d) (fun y => pay E x d y i) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro z hz y hy b c hb hc he
  let w := b • z+c • y
  have hw : w ∈ window ι d := (convex_Icc _ _) hz hy hb hc he
  let r := b • row x d z i+c • row x d y i
  have hr : r ∈ Box := (convex_Icc _ _) (row_box hx hd hz i) (row_box hx hd hy i) hb hc he
  have hl : r ≤ row x d w i := by
    intro j
    have hh : exp (w j-w i) ≤ b*exp (z j-z i)+c*exp (y j-y i) := by
      rw [show w j-w i = b • (z j-z i)+c • (y j-y i) by simp [w];ring]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) hb hc he
    have hj : 0 ≤ x j := hx.1 j
    simp only [r,row,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hj hd.le),
      congrArg (fun p => p*x j) he]
  have hi : r i = row x d w i i := by
    simp [r,row];linear_combination x i*(1-d)*he
  have hu := E.own_mono hr (row_box hx hd hw i) hl i hi
  have hm : b*E.u (row x d z i) i+c*E.u (row x d y i) i ≤ E.u r i :=
    (E.conc i).2 (row_box hx hd hz i) (row_box hx hd hy i) hb hc he
  change b * pay E x d z i + c * pay E x d y i ≤ pay E x d w i
  unfold pay
  linarith only [hu,hm,congrArg (fun p => p*E.u x i) he]

variable [Nonempty ι]
def val (E : Economy ι) (x : Vec ι) (d : ℝ) (z : Vec ι) :=
  Finset.univ.inf' Finset.univ_nonempty (pay E x d z)
def Best (E : Economy ι) (x : Vec ι) (d : ℝ) (z : Vec ι) :=
  z ∈ window ι d ∧ IsMaxOn (val E x d) (window ι d) z
variable {E : Economy ι}
theorem val_le (i : ι) : val E x d z ≤ pay E x d z i :=
  Finset.inf'_le _ (Finset.mem_univ i)
theorem lt_val {s : ℝ} : s < val E x d z ↔ ∀ i, s < pay E x d z i := by
  simp [val,Finset.lt_inf'_iff]

theorem program (E : Economy ι) (hx : x ∈ Box) (hd : 0 < d) (hd' : d ≤ 1) :
    ConcaveOn ℝ (window ι d) (val E x d) ∧ ∃ z, Best E x d z := by
  constructor
  · refine ⟨convex_Icc _ _,?_⟩
    intro z hz y hy b c hb hc he
    apply (Finset.le_inf'_iff _ _).mpr
    intro i _
    exact (add_le_add (mul_le_mul_of_nonneg_left (val_le i) hb)
      (mul_le_mul_of_nonneg_left (val_le i) hc)).trans ((pay_concave E hx hd i).2 hz hy hb hc he)
  have hc := ContinuousOn.finset_inf' (f := fun i y => pay E x d y i)
    Finset.univ_nonempty (t := window ι d) (fun i _ => pay_cont E hx hd i)
  have ct : ContinuousOn (val E x d) (window ι d) := by
    convert hc using 1
    ext z
    simp [val,Finset.inf'_apply]
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (fun _ => Real.log_nonpos hd.le hd')) ct
end PublicGoods.Scale
