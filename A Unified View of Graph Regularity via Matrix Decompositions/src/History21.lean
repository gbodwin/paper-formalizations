import Forms21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

variable (U W : Family I V) (a : I → ℝ) (c : ℝ)
def input := c • J V + freq U W a
def doneP (s : Finset I) := c • J V + ∑ i ∈ s, a i • mode U W i
def partP (s : Finset I) (i : I) := doneP U W a c s + a i • third U W i
def remain (s : Finset I) (i : I) := if i ∈ s then 0 else a i

theorem residual (s : Finset I) : input U W a c - doneP U W a c s = freq U W (remain a s) := by
  rw [input,doneP,add_sub_add_left_eq_sub,freq,freq]
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ s) (fun i => a i • mode U W i)]
  simp [remain,sum_filter,ite_smul]

theorem residual_mid (s : Finset I) (i : I) (hi : i ∉ s) (f g : V → ℝ) :
    val (input U W a c - partP U W a c s i) f g = mid U W (remain a s) i f g := by
  rw [partP,← sub_sub,residual,vSub,vMul,vThird,freq_val,mid]
  simp [remain,hi]

omit [Fintype I] in
theorem step1 [Nonempty V] (s : Finset I) (i : I) :
    sqNorm (partP U W a c s i - doneP U W a c s) = (a i)^2 * (1/3) := by
  rw [partP,add_sub_cancel_left,scale_sq,third_sq]
omit [Fintype I] in
theorem step2 [Nonempty V] (s : Finset I) (i : I) (hi : i ∉ s) :
    sqNorm (doneP U W a c (insert i s) - partP U W a c s i) = (a i)^2 * (2/3) := by
  rw [partP,doneP,doneP,sum_insert hi,add_comm (a i • mode U W i),← add_assoc,
    add_sub_add_left_eq_sub,← smul_sub,scale_sq,rest_sq]

theorem doneOrth (s : Finset I) :
    let R := input U W a c - doneP U W a c s
    val R (unit V) (unit V) = 0 ∧
    ∀ j ∈ s, ∀ t, val R (band (U.u j) t) (band (W.u j) t) = 0 := by
  dsimp only
  rw [residual]
  simp only [freq_val,onBand]
  exact ⟨onFull _ _ _,fun j h t => by simp [remain,h]⟩

variable [Nonempty V]
theorem partOrth (s : Finset I) (i : I) (hi : i ∉ s) :
    let R := input U W a c - partP U W a c s i
    val R (unit V) (unit V) = 0 ∧
    val R (band (U.u i) 1) (band (W.u i) 1) = 0 ∧
    ∀ j ∈ s, ∀ t, val R (band (U.u j) t) (band (W.u j) t) = 0 := by
  dsimp only
  simp_rw [residual_mid U W a c s i hi]
  refine ⟨?_,?_,fun j hj t => ?_⟩
  · unfold unit; simp [mid,onFull,dot,zeroMean,cross]
  · rw [onMid]; ring
  · have ne : i ≠ j := by intro e; exact hi (e.symm ▸ hj)
    simp [mid,onBand,band_dot,ne,remain,hj,cross]

theorem start (hc : 0 ≤ c) (h : ∀ i, |a i| ≤ c) :
    Maximal (input U W a c) (unit V) (unit V) c ∧ sqNorm (doneP U W a c ∅) = c^2 := by
  have h1 : Indicator (unit V) := ⟨by simp [unit],by unfold unit; rw [Ec];norm_num⟩
  refine ⟨⟨h1,h1,?_,?_⟩,?_⟩
  · unfold unit; simp [input,vAdd,vMul,vJ,freq_val,onFull,Ec,abs_of_nonneg hc]
  · intro f g hf hg
    rw [input,vAdd,vMul,vJ,freq_val,← mul_assoc]
    exact bestFull U W a hc h hf hg
  · simp [doneP,sq,sqNorm,J,tile,unit,Ec]

omit [Fintype I] in
theorem bit (i : I) {t : ℝ} (h : Sign t) : Indicator (band (U.u i) t) :=
  ⟨band_bit U i h,by rw [band_mean];norm_num⟩

theorem choosePair (s : Finset I) (i : I) (hi : i ∉ s) (ht : 0 ≤ a i)
    (h : ∀ j ∉ s, |a j| ≤ a i) :
    Maximal (input U W a c - doneP U W a c s)
      (band (U.u i) 1) (band (W.u i) 1) (a i/2) ∧
    Maximal (input U W a c - partP U W a c s i)
      (band (U.u i) (-1)) (band (W.u i) (-1)) (2*a i/3) := by
  have b : ∀ j, |remain a s j| ≤ a i := by
    intro j
    by_cases e : j ∈ s
    · simpa [remain,e] using ht
    · simpa [remain,e] using h j e
  have z : remain a s i = a i := ite_eq_right hi
  have sq : Real.sqrt ((1/2:ℝ)*(1/2)) = 1/2 := by rw [← pow_two,Real.sqrt_sq (by norm_num)]
  refine ⟨⟨bit U i (.inl rfl),bit W i (.inl rfl),?_,?_⟩,
    ⟨bit U i (.inr rfl),bit W i (.inr rfl),?_,?_⟩⟩
  · rw [band_mean,band_mean,sq,residual,freq_val,onBand,z,abs_of_nonneg (by positivity)]
    ring
  · intro f g hf hg
    rw [residual,freq_val]
    exact bestFirst U W _ ht b hf hg
  · rw [band_mean,band_mean,sq,residual_mid U W a c s i hi,onMid,z]
    rw [abs_of_nonneg (by norm_num; positivity)]
    ring
  · intro f g hf hg
    rw [residual_mid U W a c s i hi]
    have q := bestSecond U W (remain a s) i (z.symm ▸ ht) (by rw [z]; exact b) hf hg
    rwa [z] at q
end Greedy
