import Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Max
namespace BH.Source
open MeasureTheory Finset

def Best (C : Finset ℝ) (d t x : ℝ) := x ∈ C ∧ ∀ y ∈ C, |x+t-d| ≤ |y+t-d|

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (shift : Fin m → Ω → ℝ) (meas : ∀ i, AEMeasurable (shift i) μ)
    (free : ∀ i, NullSingletonClass (μ.map (shift i))) (C D : Finset ℝ) (hC : C.Nonempty)

include meas free hC in
theorem proposition1 :
    ∀ᵐ ω ∂μ, ∀ i, ∀ d ∈ D, ∃! x, Best C d (shift i ω) x := by
  apply ae_all_iff.mpr
  intro i
  apply (ae_ball_iff D.finite_toSet.countable).mpr
  intro d _
  have h : ∀ᵐ ω ∂μ, ∀ a ∈ C, ∀ b ∈ C, shift i ω ≠ d-(a+b)/2 := by
    apply (ae_ball_iff C.finite_toSet.countable).mpr
    intro a _
    apply (ae_ball_iff C.finite_toSet.countable).mpr
    intro b _
    have := free i
    apply ae_of_ae_map (meas i) (p:=fun t => t ≠ d-(a+b)/2)
    rw [ae_iff]
    simp
  filter_upwards [h] with ω hω
  obtain ⟨x,hx,hmin⟩ := C.exists_min_image (fun a => |a + shift i ω - d|) hC
  refine ⟨x,⟨hx,hmin⟩,?_⟩
  rintro y ⟨hy,hmin'⟩
  rcases abs_eq_abs.mp ((hmin y hy).antisymm (hmin' x hx)) with h₁|h₁
  · linarith
  · exact False.elim (hω x hx y hy (by linarith))

include meas free hC in
theorem unique_displacements :
    ∀ᵐ ω ∂μ, ∀ d ∈ D, ∃ a : Fin m → ℝ,
      (∀ i, Best C d (shift i ω) (a i)) ∧
      ∀ x : Fin m → ℝ, (∀ i, x i ∈ C) →
        (∑ i, (x i + shift i ω)) = (∑ i, (a i + shift i ω)) →
        x ≠ a → (∑ i, (a i + shift i ω)^2) < ∑ i, (x i + shift i ω)^2 := by
  filter_upwards [proposition1 μ shift meas free C D hC] with ω hw
  intro d hd
  let a := fun i => (hw i d hd).exists.choose
  have best (i) : Best C d (shift i ω) (a i) := (hw i d hd).exists.choose_spec
  refine ⟨a,best,?_⟩
  intro x hx hs hne
  have h := BH.centered univ d (fun i => x i + shift i ω) (fun i => a i + shift i ω)
    (fun i _ => (best i).2 (x i) (hx i)) hs
  apply lt_of_le_of_ne h.1
  intro eq
  apply hne
  funext i
  apply (hw i d hd).unique _ (best i)
  refine ⟨hx i,?_⟩
  intro y hy
  exact (h.2.mp eq i (mem_univ _)).symm.le.trans ((best i).2 y hy)

end BH.Source
#print axioms BH.Source.proposition1
#print axioms BH.Source.unique_displacements
