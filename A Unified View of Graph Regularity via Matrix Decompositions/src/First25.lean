import Rounding25
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cycle25
open Clique Appendix

theorem size5 (S : V → Bool) : ((Clique.side S).card:ℝ) = vol d S := by
  simp [Clique.side,vol,d]

theorem whole5 : ∀ C : Cut V, grid C = 25 → C = whole V := by
  decide +kernel

theorem forced (C : Cut V) (h : score (input G (ones V)) (atom (ones V) (whole V)) ≤
    score (input G (ones V)) (atom (ones V) C)) : C = whole V := by
  have hw : rect G (whole V) = 10 := by simpa [rect,inside,whole,total] using totalG
  have hs : ‖atom (ones V) (whole V)‖ = 5 := by
    rw [norm_atom]
    norm_num [Clique.side,whole,V]
    rw [show (25:ℝ)=5*5 by norm_num,Real.sqrt_mul_self (by norm_num)]
  rw [score,score,inner_atom,inner_atom,hw,hs,norm_atom,size5,size5,grid_eq,
    edges_eq,abs_of_pos (by norm_num : (0:ℝ)<10),show (10:ℝ)/5=2 by norm_num] at h
  have hp : 0 < (grid C:ℝ) := by
    by_contra! hz
    rw [Real.sqrt_eq_zero_of_nonpos hz,div_zero] at h
    norm_num at h
  have he := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp h) 2
  rw [mul_pow,Real.sq_sqrt hp.le,sq_abs] at he
  have e : (edges C)^2 = 4*grid C := by
    apply le_antisymm (enumeration C).1
    exact_mod_cast (by linarith : 4*(grid C:ℝ) ≤ (edges C:ℝ)^2)
  exact whole5 C ((enumeration C).2.1 (by exact_mod_cast hp) e)

theorem forced_mean {U : Type} [Fintype U] (A : Mat U) (b : ℝ)
    (zero : total (fun p => A p - b) = 0)
    (unique : ∀ C, score (input A (ones U)) (atom (ones U) (whole U)) ≤
      score (input A (ones U)) (atom (ones U) C) → C = whole U) :
    let X := input A (ones U)
    let a := atom (ones U)
    X - approx X a 1 = input (fun p => A p - b) (ones U) := by
  intro X a
  have hmax := chosen_max A 0 (whole U)
  have hfull : pick X a 0 = whole U := by
    apply unique
    change score (X-approx X a 0) _ ≤ score (X-approx X a 0) _ at hmax
    rw [show approx X a 0 = 0 by simp [approx,stage],sub_zero] at hmax
    exact hmax
  have hs : stage X a 1 = Submodule.span ℝ {a (whole U)} := by
    rw [grow,hfull,stage,bot_sup_eq]
  have he : X - b • a (whole U) = input (fun p => A p - b) (ones U) := by
    apply PiLp.ext
    intro p
    simp [X,input,a,atom,ones,whole,inside,root]
  have hv : b • a (whole U) ∈ stage X a 1 := by
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [approx,Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv]
  · exact he
  · intro w hw
    rw [hs] at hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [he,inner_smul_right,show a = atom (ones U) from rfl,inner_atom]
    simpa [rect,inside,whole,total] using congrArg (fun v => c*v) zero

-- Instantiate the generic cut type with the same Fintype instance used in chosen_max.
def afterOne {U : Type} [Fintype U] (A : Mat U) :=
  let X := input A (ones U)
  X - approx X (atom (ones U)) 1

theorem first : afterOne G = input R (ones V) :=
  forced_mean G (2/5) residual_zero forced

end GraphRegularity.Cycle25
