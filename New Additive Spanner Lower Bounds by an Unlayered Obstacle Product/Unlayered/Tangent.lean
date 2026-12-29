import Unlayered.Sectors
import Unlayered.Fractions

/-! A direct construction for the annulus in Appendix A. The radius
is t³ and the desired thickness is 1/t. -/
namespace Unlayered.Annulus
open Outer
noncomputable section

abbrev Point := ℤ × ℤ
def length (p : Point) := Real.sqrt ((p.1 : ℝ)^2+(p.2 : ℝ)^2)
def det (a b : ℕ) (p : Point) := (a : ℤ)*p.2-(b : ℤ)*p.1

theorem centered (z m : ℤ) (h : 0 < m) :
    ∃ k : ℤ, -(m) ≤ 2*(z-m*k) ∧ 2*(z-m*k) ≤ m := by
  have h₁ := Int.emod_nonneg (2*z+m) (by omega : 2*m ≠ 0)
  have h₂ := Int.emod_lt_of_pos (2*z+m) (by omega : 0 < 2*m)
  have h₃ := Int.emod_add_mul_ediv (2*z+m) (2*m)
  refine ⟨(2*z+m)/(2*m),?_⟩
  constructor <;> linarith

theorem lattice (a b : ℕ) (h : ℤ) (ha : 0 < a)
    (hp : ∃ u v : ℤ, (a : ℤ)*u+(b : ℤ)*v = 1) :
    ∃ p : Point, (a : ℤ)*p.1+(b : ℤ)*p.2 = h ∧
      2*|det a b p| ≤ (a : ℤ)^2+(b : ℤ)^2 := by
  obtain ⟨u,v,hu⟩ := hp
  obtain ⟨k,hk,hk'⟩ := centered ((a : ℤ)*(h*v)-(b : ℤ)*(h*u))
    ((a : ℤ)^2+(b : ℤ)^2) (by positivity)
  refine ⟨(h*u+(b : ℤ)*k,h*v-(a : ℤ)*k),?_,?_⟩
  · dsimp only
    linarith only [congrArg (h * ·) hu]
  · rw [← abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),← abs_mul,abs_le]
    simp only [det]
    constructor <;> linarith only [hk,hk']

def Normal (t : ℝ) (a b : ℕ) :=
  150*t ≤ 100*(a : ℝ) ∧ 100*(a : ℝ) ≤ 151*t ∧
  t ≤ 1600*(b : ℝ) ∧ 100*(b : ℝ) ≤ t ∧
  ∃ u v : ℤ, (a : ℤ)*u+(b : ℤ)*v = 1

structure Band (t : ℝ) (a b : ℕ) (p : Point) : Prop where
  inner : t^3 - 1/t ≤ length p
  outer : length p ≤ t^3
  near : |(a : ℝ)*p.2-(b : ℝ)*p.1| ≤ 2*t^2
  projected : 3*t^4 - 3 ≤ 2*((a : ℝ)*p.1+(b : ℝ)*p.2)

variable {t : ℝ} {a b : ℕ}

theorem normal_size (ht : 1000 ≤ t) (h : Normal t a b) :
    3*t ≤ 2*Real.sqrt ((a : ℝ)^2+(b : ℝ)^2) ∧
    20*Real.sqrt ((a : ℝ)^2+(b : ℝ)^2) ≤ 31*t := by
  have hp : 0 < t := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ (a : ℝ)^2+(b : ℝ)^2 by positivity)
  obtain ⟨ha,hb,_,hc,_⟩ := h
  have h₁ := pow_le_pow_left₀ (by positivity) ha 2
  have h₂ := pow_le_pow_left₀ (by positivity) hb 2
  have h₃ := pow_le_pow_left₀ (by positivity) hc 2
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,h₁,sq_nonneg (b : ℝ)]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,h₂,h₃,sq_nonneg t]

theorem safe {l z d : ℝ} (ht : 1000 ≤ t) (hl : 3*t ≤ 2*l) (hl' : 20*l ≤ 31*t)
    (hz : 2*z ≤ 2*t^3*l-1) (hz' : 2*t^3*l-3 ≤ 2*z) (hd : 2*|d| ≤ l^2) :
    z^2 + d^2 ≤ (t^3*l)^2 := by
  have hp : 0 < l := by linarith
  have ht' : 0 < t := by linarith
  have hh : 1000 ≤ t^3 := by linarith only [pow_le_pow_left₀ (by norm_num) ht 3]
  have h₁ : l^3 ≤ (19/5)*t^3 := by
    linarith only [pow_le_pow_left₀ (by positivity) hl' 3,pow_pos ht' 3]
  have h₂ : 100 ≤ t^3*l := by
    have h : 1 ≤ l := by linarith
    linarith only [hh,le_mul_of_one_le_right (by positivity : 0 ≤ t^3) h]
  have h₃ : 2*z ≤ 2*t^3*l-1 := hz
  have h₄ := pow_le_pow_left₀ (by linarith : 0 ≤ 2*z) h₃ 2
  have h₅ := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow,sq_abs] at h₅
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₁ hp.le,h₂]

theorem lower {l z : ℝ} (ht : 1000 ≤ t) (hl : 3*t ≤ 2*l) (hz : 2*t^3*l-3 ≤ 2*z) :
    (t^3 - 1/t)*l ≤ z := by
  have ht' : 0 < t := by linarith
  have hh : 3 ≤ 2*(1/t*l) := by
    rw [div_mul_eq_mul_div,one_mul,← mul_div_assoc,le_div_iff₀ ht']
    exact hl
  linarith

theorem exists_band (ht : 1000 ≤ t) (h : Normal t a b) : ∃ p : Point, Band t a b p := by
  let l := Real.sqrt ((a : ℝ)^2+(b : ℝ)^2)
  let z := ⌊t^3*l-1/2⌋
  obtain ⟨hl,hl'⟩ := normal_size ht h
  change 3*t ≤ 2*l at hl
  change 20*l ≤ 31*t at hl'
  have hp : 0 < l := by linarith
  have ht' : 0 < t := by linarith
  have hz : 2*(z : ℝ) ≤ 2*t^3*l-1 := by
    unfold z;linarith only [Int.floor_le (t^3*l-1/2)]
  have hz' : 2*t^3*l-3 ≤ 2*(z : ℝ) := by
    unfold z;linarith only [Int.lt_floor_add_one (t^3*l-1/2)]
  have ha : 0 < a := by
    have h' : 0 < (a : ℝ) := by linarith [h.1]
    exact_mod_cast h'
  obtain ⟨p,hp',hd⟩ := lattice a b z ha h.2.2.2.2
  have he : (a : ℝ)*p.1+(b : ℝ)*p.2 = z := by exact_mod_cast hp'
  have hs : l^2 = (a : ℝ)^2+(b : ℝ)^2 := Real.sq_sqrt (by positivity)
  have hd' : 2*|(a : ℝ)*p.2-(b : ℝ)*p.1| ≤ l^2 := by
    rw [hs];unfold det at hd;exact_mod_cast hd
  have hid : (length p*l)^2 = (z : ℝ)^2 + ((a : ℝ)*p.2-(b : ℝ)*p.1)^2 := by
    rw [mul_pow,length,Real.sq_sqrt (by positivity),hs,← he]
    ring
  refine ⟨p,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    refine (lower ht hl hz').trans (le_of_sq_le_sq ?_ (by unfold length; positivity))
    rw [hid];exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_mul_le_mul_right _ hp
    exact le_of_sq_le_sq (hid.le.trans (safe ht hl hl' hz hz' hd')) (by positivity)
  · linarith only [hd',pow_le_pow_left₀ (by positivity) hl' 2,sq_nonneg t]
  · rw [he];linarith only [hz',mul_le_mul_of_nonneg_left hl (show 0 ≤ t^3 by positivity)]
end
end Unlayered.Annulus
