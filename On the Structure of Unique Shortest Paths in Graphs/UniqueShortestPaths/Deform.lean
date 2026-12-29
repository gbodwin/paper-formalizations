import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Local orientation via homotopies of displacement maps on punctured
neighborhoods. The homotopies take values in the punctured plane throughout. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped unitInterval ComplexConjugate
variable {X : Type*} [TopologicalSpace X]

def Deform (f g : X → ℂ) : Prop :=
  ∃ (hf : Continuous f) (hg : Continuous g),
    ContinuousMap.HomotopicWith ⟨f,hf⟩ ⟨g,hg⟩ (fun k => ∀ x, k x ≠ 0)

namespace Deform
variable {f g h : X → ℂ}

theorem trans (a : Deform f g) (b : Deform g h) : Deform f h := by
  obtain ⟨hf,_,u⟩ := a
  obtain ⟨_,hh,v⟩ := b
  exact ⟨hf,hh,u.trans v⟩

theorem symm (a : Deform f g) : Deform g f := by
  obtain ⟨hf,hg,u⟩ := a
  exact ⟨hg,hf,u.symm⟩

theorem refl (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : Deform f f :=
  ⟨hf,hf,.refl _ hne⟩

theorem scale (hf : Continuous f) (hne : ∀ x, f x ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    Deform f (fun x => c * f x) := by
  refine ⟨hf,continuous_const.mul hf,⟨{
    toFun := fun z => Complex.exp (z.1.val * Complex.log c) * f z.2
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x; simp
  · intro x; simp [Complex.exp_log hc]
  intro t x
  exact mul_ne_zero (Complex.exp_ne_zero _) (hne x)

theorem straight (hf : Continuous f) (hg : Continuous g)
    (h1 : ∀ x, f x ≠ 0) (h2 : ∀ x, g x ≠ 0)
    (ha : ∀ x (a : ℝ), 0 < a → f x ≠ -(a : ℂ) * g x) : Deform f g := by
  refine ⟨hf,hg,⟨{
    toFun := fun z => (1 - (z.1.val : ℂ)) * f z.2 + z.1.val * g z.2
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x; simp
  · intro x; simp
  intro t x
  change (1 - (t.val : ℂ)) * f x + t.val * g x ≠ 0
  rcases t.property.1.eq_or_lt with ht|ht
  · simpa [← ht] using h1 x
  rcases t.property.2.eq_or_lt with hk|hk
  · simpa [hk] using h2 x
  intro e
  apply ha x (t.val / (1-t.val)) (div_pos ht (sub_pos.mpr hk))
  have hn : (1 : ℂ) - t.val ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hk).ne'
  push_cast
  field_simp
  linear_combination e

end Deform

def radial (z w : ℂ) : ℂ := ⟨‖w‖ - ‖z‖,(conj z * (w - z)).im⟩

theorem radial_cont (z : ℂ) : Continuous (radial z) := by
  have he : radial z = fun w => ((‖w‖ - ‖z‖ : ℝ) : ℂ) +
      (((conj z * (w - z)).im : ℝ) : ℂ) * Complex.I := by
    funext w; apply Complex.ext <;> simp [radial]
  rw [he]
  fun_prop

def RaySafe (z w : ℂ) : Prop :=
  (conj z * (w - z)).im = 0 →
    (conj z * (w - z)).re = ‖z‖ * (‖w‖ - ‖z‖)

theorem radial_ne {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ z) (h : RaySafe z w) : radial z w ≠ 0 := by
  intro e
  have hr : ‖w‖ - ‖z‖ = 0 := congrArg Complex.re e
  have hi : (conj z * (w-z)).im = 0 := congrArg Complex.im e
  exact mul_ne_zero (show conj z ≠ 0 by simpa using hz) (sub_ne_zero.mpr hw)
    (Complex.ext (by rw [h hi,hr,mul_zero]; rfl) hi)

theorem deform_radial {f : X → ℂ} (hf : Continuous f) {z : ℂ} (hz : z ≠ 0)
    (hne : ∀ x, f x ≠ z) (hs : ∀ x, RaySafe z (f x)) :
    Deform (fun x => f x - z) (fun x => radial z (f x)) := by
  have hc : conj z ≠ 0 := by simpa using hz
  have hd := hf.sub (continuous_const (y := z))
  refine (Deform.scale hd (fun x => sub_ne_zero.mpr (hne x)) _ hc).trans
    (Deform.straight (continuous_const.mul hd) ((radial_cont z).comp hf)
      (fun x => mul_ne_zero hc (sub_ne_zero.mpr (hne x)))
      (fun x => radial_ne hz (hne x) (hs x)) ?_)
  intro x a ha he
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  rw [Complex.mul_im (-(a : ℂ))] at hi
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,add_zero,radial] at hi
  have e : (conj z * (f x - z)).im = 0 := by
    apply (mul_eq_zero.mp (show (1+a) * (conj z * (f x - z)).im = 0 by
      linear_combination hi)).resolve_left
    positivity
  simp only [Pi.sub_apply] at hr
  rw [hs x e,Complex.mul_re] at hr
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero,radial] at hr
  have er := (mul_eq_zero.mp (show (‖z‖ + a) * (‖f x‖ - ‖z‖) = 0 by
    linear_combination hr)).resolve_left (by positivity)
  exact radial_ne hz (hne x) (hs x) (Complex.ext er e)

end UniqueShortestPaths.Surface
