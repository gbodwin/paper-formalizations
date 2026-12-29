import Select21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

abbrev Mat (V : Type) := V → V → ℝ
def val (A : Mat V) (f g : V → ℝ) := E fun x => E fun y => A x y * f x * g y
def unit (V : Type) : V → ℝ := fun _ => 1
def tile (f g : V → ℝ) : Mat V := fun x y => f x * g y
def J (V : Type) := tile (unit V) (unit V)
theorem vTile (u v f g : V → ℝ) :
    val (tile u v) f g = dot u f * dot v g := by
  have e (x y : V) : tile u v x y * f x * g y = (u x*f x)*(v y*g y) := by unfold tile; ring
  unfold val
  simp_rw [e,Em,Er]
  rfl
theorem vJ (f g : V → ℝ) : val (J V) f g = E f * E g := by simp [J,vTile,dot,unit]
theorem vAdd (A B : Mat V) (f g : V → ℝ) :
    val (A+B) f g = val A f g + val B f g := by simp only [val,Pi.add_apply,add_mul,Ea]
theorem vSub (A B : Mat V) (f g : V → ℝ) :
    val (A-B) f g = val A f g - val B f g := by simp only [val,Pi.sub_apply,sub_mul,Es]
theorem vMul (c : ℝ) (A : Mat V) (f g : V → ℝ) :
    val (c • A) f g = c * val A f g := by simp only [val,Pi.smul_apply,smul_eq_mul,mul_assoc,Em]
omit [Fintype I] in
theorem vSum (s : Finset I) (K : I → Mat V) (f g : V → ℝ) :
    val (∑ i ∈ s, K i) f g = ∑ i ∈ s, val (K i) f g := by
  induction s using Finset.induction_on with
  | empty => simp [val,E]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,vAdd,ih]

def Indicator (f : V → ℝ) := (∀ x, f x = 0 ∨ f x = 1) ∧ 0 < E f

theorem normalized {f : V → ℝ} (h : Indicator f) :
    Test (fun x => f x / Real.sqrt (E f)) := by
  have hp := Real.sqrt_pos.mpr h.2
  refine ⟨fun x => div_nonneg ?_ hp.le,?_⟩
  · rcases h.1 x with a|a <;> simp [a]
  · have e (x) : f x / Real.sqrt (E f) * (f x / Real.sqrt (E f)) = (1/E f) * f x := by
      rw [← sq,div_pow,Real.sq_sqrt h.2.le]
      rcases h.1 x with a|a <;> simp [a]
    unfold dot
    simp_rw [e,Em]
    rw [one_div,inv_mul_cancel₀ h.2.ne']

def Maximal (A : Mat V) (u v : V → ℝ) (s : ℝ) :=
  Indicator u ∧ Indicator v ∧
  |val A u v| = s * Real.sqrt (E u * E v) ∧
  ∀ f g, Test f → Test g → |val A f g| ≤ s

theorem greedy {A : Mat V} {u v : V → ℝ} {s : ℝ} (h : Maximal A u v s)
    {f g : V → ℝ} (hf : Indicator f) (hg : Indicator g) :
    |val A f g| / Real.sqrt (E f * E g) ≤ |val A u v| / Real.sqrt (E u * E v) := by
  have q := h.2.2.2 _ _ (normalized hf) (normalized hg)
  have e (x y) : A x y * (f x / Real.sqrt (E f)) * (g y / Real.sqrt (E g)) =
      (A x y * f x * g y) * (Real.sqrt (E f * E g))⁻¹ := by
    rw [Real.sqrt_mul hf.2.le,mul_inv]
    simp only [div_eq_mul_inv]
    ring
  unfold val at q
  simp_rw [e,Er] at q
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at q
  rw [h.2.2.1,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (mul_pos h.1.2 h.2.1.2)).ne',div_eq_mul_inv]
  exact q

variable (U W : Family I V)
def mode (i : I) := tile (U.u i) (W.u i)
def cut (i : I) (s : ℝ) := tile (band (U.u i) s) (band (W.u i) s)
def freq (a : I → ℝ) : Mat V := ∑ i, a i • mode U W i
theorem freq_val (a : I → ℝ) (f g : V → ℝ) :
    val (freq U W a) f g = eval U W a f g := by
  simp only [freq,mode,vSum,vMul,vTile,eval,mul_assoc]

def third (i : I) := (4/3:ℝ) • cut U W i 1 - (1/3:ℝ) • J V
omit [Fintype I] in
theorem via_band (i : I) (f : V → ℝ) (s : ℝ) :
    dot (band (U.u i) s) f = (E f + s * dot (U.u i) f)/2 := by
  have e (x) : band (U.u i) s x * f x = (f x + s * (U.u i x * f x)) * (2:ℝ)⁻¹ := by unfold band; ring
  unfold dot
  simp_rw [e,Er,Ea,Em]
  ring
omit [Fintype I] in
theorem vThird (i : I) (f g : V → ℝ) :
    val (third U W i) f g = cross (dot (U.u i) f) (dot (W.u i) g) (E f) (E g) := by
  rw [third,vSub,vMul,vMul,vJ,cut,vTile,via_band,via_band,cross]
  ring
omit [Fintype I] in
theorem pairIdentity (i : I) : mode U W i =
    (2:ℝ) • cut U W i 1 + (2:ℝ) • cut U W i (-1) - J V := by
  funext x y
  simp only [mode,J,unit,cut,tile,band,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def sqNorm (A : Mat V) := E (fun x => E fun y => A x y * A x y)
omit [Fintype I] in
theorem third_sq [Nonempty V] (i : I) : sqNorm (third U W i) = 1/3 := by
  have h (x y) : third U W i x y * third U W i x y =
      (1/3:ℝ) + (2/9:ℝ)*U.u i x + ((2/9:ℝ)+(2/9:ℝ)*U.u i x)*W.u i y := by
    rcases U.sign i x with a|a <;> rcases W.sign i y with b|b <;>
      norm_num [third,cut,tile,J,unit,band,a,b]
  unfold sqNorm
  simp only [h,Ea,Em,Ec,zeroMean,mul_zero,add_zero]
omit [Fintype I] in
theorem rest_sq [Nonempty V] (i : I) : sqNorm (mode U W i - third U W i) = 2/3 := by
  let R := mode U W i - third U W i
  have h (x y) : R x y * R x y =
      (2/3:ℝ) + (-4/9:ℝ)*U.u i x + ((-4/9:ℝ)+(2/9:ℝ)*U.u i x)*W.u i y := by
    rcases U.sign i x with a|a <;> rcases W.sign i y with b|b <;>
      norm_num [R,mode,third,cut,tile,J,unit,band,a,b]
  change sqNorm R = _
  unfold sqNorm
  simp only [h,Ea,Em,Ec,zeroMean,mul_zero,add_zero]
theorem scale_sq (A : Mat V) (c : ℝ) : sqNorm (c • A) = c^2 * sqNorm A := by
  have e (x y) : (c • A) x y * (c • A) x y = c^2 * (A x y * A x y) := by simp;ring
  simp only [sqNorm,e,Em]
end Greedy
