import PublicGoods.ValueBarrier
import PublicGoods.Queries
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Twin
open ValueBarrier
abbrev A := Fin 2
abbrev V := Vec A
def a : V := fun _ => 1/2
def gap (y : V) := y 1 - y 0
def f (d t : ℝ) := 6*t + arc d t
def u (d : ℝ) (y : V) (i : A) :=
  if i = 0 then 1/2 + (f d (gap y) - (y 0 - 1/2)^2)/16 else 1/2 - gap y / 16
variable {d : ℝ} {x y : V}

theorem a_box : a ∈ Box := by constructor <;> intro i <;> norm_num [a]
theorem a_pos (i : A) : 0 < a i := by norm_num [a]
theorem gap_mem (hy : y ∈ Box) : gap y ∈ Icc (-1 : ℝ) 1 := by
  have hl : ∀ i, 0 ≤ y i := hy.1
  have hu : ∀ i, y i ≤ 1 := hy.2
  unfold gap
  constructor <;> linarith [hl 0,hl 1,hu 0,hu 1]

theorem along (hd : bounded d) {s t : ℝ} (ht : t ≤ 1) (hs : s < t) : f d s < f d t := by
  obtain ⟨m,hm⟩ := support hd.1 t
  have he := hm 2
  rw [outside (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [hd.2])] at he
  have hb := (affine_bounds hd.1 t).1
  have h : -6 < m := by
    by_contra! hn
    nlinarith [mul_le_of_le_one_right hd.1 ht,hd.2,
      mul_le_mul_of_nonneg_right hn (show 0 ≤ 2-t by linarith)]
  unfold f
  nlinarith [hm s,mul_pos (sub_pos.mpr hs) (show 0 < 6 + m by linarith)]

theorem center (hd : bounded d) (i : A) : u d a i = 1/2 := by
  simp [u,a,gap,f,arc,hd.1]

theorem range_bound (hd : bounded d) (hy : y ∈ Box) :
    u d y ∈ Box := by
  have ht := gap_mem hy
  have he : f d (-1) = -7 := by unfold f;rw [outside (by norm_num;linarith [hd.2])];norm_num
  have lo : -7 ≤ f d (gap y) := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,he]
    exact he.ge.trans (along hd ht.2 h).le
  have hi : f d (gap y) ≤ 7 := by
    unfold f;linarith [(affine_bounds hd.1 (gap y)).1,mul_le_of_le_one_right hd.1 ht.2,hd.2,ht.2]
  have l : 0 ≤ y 0 := hy.1 0
  have r : y 0 ≤ 1 := hy.2 0
  have hh : (y 0 - 1/2)^2 ≤ 1/4 := by nlinarith
  constructor <;> intro i <;> simp only [Pi.zero_apply,Pi.one_apply,u] <;> split <;>
    linarith [ht.1,ht.2,sq_nonneg (y 0-1/2)]

theorem external (hd : bounded d) (_hx : x ∈ Box) (hy : y ∈ Box) (hl : x < y)
    (i : A) (he : x i = y i) : u d x i < u d y i := by
  fin_cases i
  · change x 0 = y 0 at he
    have hh : x 1 < y 1 := lt_of_le_of_ne (hl.le 1) fun h =>
      hl.ne (funext fun j => by fin_cases j; exact he; exact h)
    have hg := along hd (gap_mem hy).2 (show gap x < gap y by unfold gap;linarith)
    simp only [u,↓reduceIte,Fin.zero_eta] at *
    rw [he]
    linarith
  change x 1 = y 1 at he
  have hh : x 0 < y 0 := lt_of_le_of_ne (hl.le 0) fun h =>
    hl.ne (funext fun j => by fin_cases j; exact h; exact he)
  change u d x 1 < u d y 1
  norm_num [u,gap]
  linarith

theorem concave (hd : bounded d) (i : A) : ConcaveOn ℝ Box (fun y => u d y i) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ b c hb hc he
  let z := b • x + c • y
  obtain ⟨m,hm⟩ := support hd.1 (gap z)
  have hr (w : V) : f d (gap w) - (w 0 - 1/2)^2 ≤
      f d (gap z) - (z 0 - 1/2)^2 + (6+m)*(gap w - gap z) -
      2*(z 0 - 1/2)*(w 0 - z 0) := by
    unfold f
    nlinarith [hm (gap w),sq_nonneg (w 0 - z 0)]
  have h1 := mul_le_mul_of_nonneg_left (hr x) hb
  have h2 := mul_le_mul_of_nonneg_left (hr y) hc
  change b * u d x i + c * u d y i ≤ u d z i
  simp only [u]
  split
  · have hs : b * gap x + c * gap y = gap z := by simp [gap,z];ring
    have hu : b * x 0 + c * y 0 = z 0 := rfl
    linear_combination h1 / 16 + h2 / 16 +
      (1/2 + (f d (gap z) - (z 0 - 1/2)^2 - (6+m)*gap z + 2*(z 0 - 1/2)*z 0)/16)*he +
      ((6+m)/16)*hs - (2*(z 0 - 1/2)/16)*hu
  simp only [gap,z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith

def game (d : ℝ) (hd : bounded d) : Economy A where
  u := u d
  range := fun _ hy => range_bound hd hy
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    unfold u f gap
    split
    · have h := arc_cont hd.1
      fun_prop
    fun_prop
  ext := fun hx hy hl i he => external hd hx hy hl i he
  conc := concave hd

end PublicGoods.Twin
