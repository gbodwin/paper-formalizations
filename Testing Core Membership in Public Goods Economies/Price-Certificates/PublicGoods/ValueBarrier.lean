import PublicGoods.Model
import Mathlib.Analysis.Convex.Continuous
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.ValueBarrier

/-- At radius zero this is the centered quadratic. At a positive radius
replace the central arc by a chord followed by a tangent. -/
def arc (d t : ℝ) : ℝ :=
  if -d ≤ t ∧ t ≤ d then min (d*t) (d^2-2*d*t) else -t^2

theorem outside {d t : ℝ} (h : d ≤ |t|) : arc d t = -t^2 := by
  unfold arc
  split
  · rename_i ht
    rcases le_abs.mp h with hi|hi
    · rw [le_antisymm ht.2 hi,min_eq_right (by nlinarith [sq_nonneg d])]; ring
    · rw [show t = -d by linarith [ht.1],min_eq_left (by nlinarith [sq_nonneg d])]; ring
  rfl

theorem affine_bounds {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    arc d t ≤ d*t ∧ arc d t ≤ d^2-2*d*t := by
  unfold arc
  split
  · exact ⟨min_le_left _ _,min_le_right _ _⟩
  rename_i h
  push Not at h
  refine ⟨?_,by nlinarith [sq_nonneg (t-d)]⟩
  by_cases he : -d ≤ t
  · nlinarith [h he]
  nlinarith

theorem support {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    ∃ m : ℝ, ∀ s, arc d s ≤ arc d t + m * (s-t) := by
  by_cases h : -d ≤ t ∧ t ≤ d
  · rw [arc,ite_eq_left h]
    rcases le_total (d*t) (d^2-2*d*t) with hh|hh
    · rw [min_eq_left hh]
      exact ⟨d,fun s => by linarith [(affine_bounds hd s).1]⟩
    rw [min_eq_right hh]
    exact ⟨-2*d,fun s => by linarith [(affine_bounds hd s).2]⟩
  refine ⟨-2*t,fun s => ?_⟩
  conv_rhs => rw [arc,ite_eq_right h]
  by_cases hs : -d ≤ s ∧ s ≤ d
  · by_cases he : -d ≤ t
    · have hu : d < t := lt_of_not_ge (fun hl => h ⟨he,hl⟩)
      nlinarith [(affine_bounds hd s).2,mul_nonneg (sub_nonneg.mpr hu.le)
        (show 0 ≤ t+d-2*s by linarith [hs.2])]
    nlinarith [(affine_bounds hd s).1,mul_nonneg (show 0 ≤ -t-d by linarith)
      (show 0 ≤ -t+d+2*s by linarith [hs.1]),mul_nonneg hd (show 0 ≤ s+d by linarith [hs.1])]
  rw [arc,ite_eq_right hs]
  nlinarith [sq_nonneg (t-s)]

theorem arc_cont {d : ℝ} (hd : 0 ≤ d) : Continuous (arc d) := by
  have hc : ConcaveOn ℝ univ (arc d) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb he
    simp only [smul_eq_mul]
    obtain ⟨m,hm⟩ := support hd (a*x+b*y)
    have h1 := mul_le_mul_of_nonneg_left (hm x) ha
    have h2 := mul_le_mul_of_nonneg_left (hm y) hb
    rw [show b = 1-a by linarith] at h1 h2 ⊢
    linarith
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

abbrev bounded (d : ℝ) := d ∈ Icc (0:ℝ) (1/2)
def single (d : ℝ) (hd : bounded d) : Economy Unit where
  u x _ := 1/2 + arc d (x () - 1/2)
  range := by
    intro x hx
    have hl : 0 ≤ x () := hx.1 ()
    have hu : x () ≤ 1 := hx.2 ()
    have hu' := hd.2
    have hl' := hd.1
    have lo : -(1/4:ℝ) ≤ arc d (x ()-1/2) := by
      unfold arc
      split
      · rw [le_min_iff]
        constructor <;> nlinarith [mul_nonneg hl hl',mul_nonneg hl' (sub_nonneg.mpr hu),
          sq_nonneg (d-1/2)]
      nlinarith
    have hi := (affine_bounds hl' (x ()-1/2)).1
    constructor <;> intro i <;> change _ ≤ (_ : ℝ)
    · change 0 ≤ 1/2 + arc d (x ()-1/2)
      linarith
    change 1/2 + arc d (x ()-1/2) ≤ 1
    nlinarith [mul_nonneg hl' (sub_nonneg.mpr hu)]
  cont := (continuous_pi fun _ => continuous_const.add
    ((arc_cont hd.1).comp ((continuous_apply ()).sub continuous_const))).continuousOn
  ext := fun _ _ h i he => (h.ne (funext fun j => by cases i; cases j; exact he)).elim
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ a b ha hb he
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    obtain ⟨m,hm⟩ := support hd.1 (a*x ()+b*y ()-1/2)
    have h1 := mul_le_mul_of_nonneg_left (hm (x ()-1/2)) ha
    have h2 := mul_le_mul_of_nonneg_left (hm (y ()-1/2)) hb
    rw [show b = 1-a by linarith] at h1 h2 ⊢
    linarith

def center : Vec Unit := fun _ => 1/2
def base := single 0 (by norm_num [bounded])

theorem centered (d : ℝ) (hd : bounded d) (i : Unit) : (single d hd).u center i = 1/2 := by
  simp [single,center,arc,hd.1]

theorem stable : base.Core center := by
  rintro C x ⟨⟨i,hi⟩,_,_,hg⟩
  have h := hg i hi
  unfold base at h
  rw [centered] at h
  simp only [single,outside (abs_nonneg _)] at h
  linarith [sq_nonneg (x ()-1/2)]

theorem blocked {d : ℝ} (hd : bounded d) (hp : 0 < d) : ¬ (single d hd).Core center := by
  intro h
  apply h univ (fun _ => 1/2+d/3)
  refine ⟨univ_nonempty,?_,by simp [Economy.Supported],?_⟩
  · constructor <;> intro i
    · change 0 ≤ (1:ℝ)/2+d/3; linarith
    change (1:ℝ)/2+d/3 ≤ 1; linarith [hd.2]
  intro i _
  rw [centered]
  change (1:ℝ)/2 < 1/2 + arc d (1/2+d/3-1/2)
  rw [arc,ite_eq_left (by constructor <;> linarith),lt_add_iff_pos_right,lt_min_iff]
  constructor <;> nlinarith

end PublicGoods.ValueBarrier

