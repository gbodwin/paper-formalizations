import Orientation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Better.Noise
open MeasureTheory Finset
variable {A : Type*}

noncomputable def charge {n : ℕ} (u : Fin n → A) : (A → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, LinearMap.proj (u i)

def Separates (z : A → ℝ) :=
  ∀ (n : ℕ) (u v : Fin n → A), charge u z = charge v z → charge u = charge v

variable [Fintype A]

theorem generic : ∀ᵐ z : A → ℝ, Separates z := by
  classical
  unfold Separates
  simp only [ae_all_iff]
  intro n u v
  by_cases eq : charge u = charge v
  · exact Filter.Eventually.of_forall fun _ _ => eq
  have proper : LinearMap.ker (charge u - charge v) ≠ ⊤ := by
    rwa [Ne,LinearMap.ker_eq_top,sub_eq_zero]
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ proper)
  intro z hz
  have h : charge u z = charge v z := of_not_not (fun e => hz (fun y => (e y).elim))
  exact LinearMap.mem_ker.mpr (by simp [h])

def cube (A : Type*) := Set.univ.pi (fun _ : A => Set.Ioo (0:ℝ) 1)
noncomputable def uniform (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  volume.restrict (cube A)

instance uniform_probability : IsProbabilityMeasure (uniform A) := by
  constructor
  rw [uniform,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  change Measure.pi (fun _ : A => (volume : Measure ℝ)) (cube A) = 1
  simp [cube,Measure.pi_pi,Real.volume_Ioo]

theorem generic_uniform : ∀ᵐ z ∂uniform A, Separates z ∧ ∀ i, 0 < z i ∧ z i < 1 := by
  have h : ∀ᵐ z ∂uniform A, Separates z := ae_mono Measure.restrict_le_self generic
  have mem : ∀ᵐ z ∂uniform A, z ∈ cube A :=
    ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  exact (h.and mem).mono fun _ hz => ⟨hz.1,fun i => hz.2 i (Set.mem_univ _)⟩
end Better.Noise
