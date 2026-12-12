import DirectedFlowCutGap.RationalLPCertificate
import Mathlib.Algebra.BigOperators.Fin

/-! Infeasible rational affine systems have the certificate verified by
the dual checker. Projection rows lift to nonnegative combinations. -/
namespace DirectedFlowCutGap.RationalLPDualComplete

open scoped BigOperators
open RationalFourierMotzkin (Row solve reduce equalRows lowerRows upperRows)

private def mix {n : ℕ} (rows : List (Row n)) (weight : Fin rows.length → ℚ) : Row n :=
  ⟨fun j => ∑ i, weight i * (rows.get i).coeff j, ∑ i, weight i * (rows.get i).constant⟩

private def scaleAdd {n : ℕ} (a b : ℚ) (r s : Row n) : Row n :=
  ⟨fun j => a*r.coeff j+b*s.coeff j,a*r.constant+b*s.constant⟩

private def zeroHead {n : ℕ} (r : Row n) : Row (n+1) :=
  ⟨Fin.cons 0 r.coeff,r.constant⟩

private theorem row_eq {n : ℕ} {r s : Row n}
    (coef : ∀ i, r.coeff i = s.coeff i) (value : r.constant = s.constant) : r = s := by
  cases r
  cases s
  congr
  exact funext coef

private def combined {n : ℕ} (rows : List (Row n)) (r : Row n) : Prop :=
  ∃ weights : Fin rows.length → ℚ, (∀ i, 0 ≤ weights i) ∧ mix rows weights = r

private theorem combined_row {n : ℕ} {rows : List (Row n)} {r : Row n} (inside : r ∈ rows) :
    combined rows r := by
  classical
  obtain ⟨i,rfl⟩ := List.get_of_mem inside
  refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,?_⟩
  · simp [apply_ite]
  · apply row_eq
    · intro j
      simp [mix,ite_mul]
    · simp [mix,ite_mul]

private theorem combined_scaleAdd {n : ℕ} {rows : List (Row n)} {a b : ℚ} {r s : Row n}
    (an : 0 ≤ a) (bn : 0 ≤ b) (hr : combined rows r) (hs : combined rows s) :
    combined rows (scaleAdd a b r s) := by
  obtain ⟨u,up,rfl⟩ := hr
  obtain ⟨v,vp,rfl⟩ := hs
  refine ⟨fun i => a*u i+b*v i,fun i => add_nonneg (mul_nonneg an (up i)) (mul_nonneg bn (vp i)),?_⟩
  apply row_eq
  · intro j
    simp only [mix,scaleAdd,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  · simp only [mix,scaleAdd,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

private theorem equal_lift {n : ℕ} {r : Row (n+1)} (zero : r.coeff 0 = 0) :
    zeroHead r.tail = r := by
  apply row_eq
  · intro j
    cases j using Fin.cases with
    | zero => exact zero.symm
    | succ j => rfl
  · rfl

private theorem cross_lift {n : ℕ} {l u : Row (n+1)} (lo : 0 < l.coeff 0) (hi : u.coeff 0 < 0) :
    zeroHead (u.endpoint.sub l.endpoint) = scaleAdd (-(u.coeff 0)⁻¹) ((l.coeff 0)⁻¹) u l := by
  apply row_eq
  · intro j
    cases j using Fin.cases with
    | zero =>
      simp [zeroHead,scaleAdd,inv_mul_cancel₀ (ne_of_lt hi),inv_mul_cancel₀ (ne_of_gt lo)]
    | succ j =>
      change -u.coeff j.succ/u.coeff 0 - (-l.coeff j.succ/l.coeff 0) =
        -(u.coeff 0)⁻¹ * u.coeff j.succ + (l.coeff 0)⁻¹ * l.coeff j.succ
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
  · change -u.constant/u.coeff 0 - (-l.constant/l.coeff 0) =
      -(u.coeff 0)⁻¹ * u.constant + (l.coeff 0)⁻¹ * l.constant
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring

private theorem projection_combined {n : ℕ} (rows : List (Row (n+1))) {r : Row n} (inside : r ∈ reduce rows) :
    combined rows (zeroHead r) := by
  rw [RationalFourierMotzkin.reduce_unstored] at inside
  simp only [List.mem_append,List.mem_map,List.mem_flatMap] at inside
  rcases inside with ⟨eq,he,rfl⟩ | ⟨l,hl,u,hu,rfl⟩
  · obtain ⟨present,zero⟩ := List.mem_filter.mp he
    rw [equal_lift (by simpa using zero)]
    exact combined_row present
  · obtain ⟨lp,lo⟩ := List.mem_filter.mp hl
    obtain ⟨up,hi⟩ := List.mem_filter.mp hu
    have low : 0 < l.coeff 0 := by simpa using lo
    have high : u.coeff 0 < 0 := by simpa using hi
    rw [cross_lift low high]
    exact combined_scaleAdd (neg_nonneg.mpr (inv_nonpos.mpr high.le)) (inv_nonneg.mpr low.le)
      (combined_row up) (combined_row lp)

private theorem projection_certificate {n : ℕ} (rows : List (Row (n+1)))
    (coeff : Fin (reduce rows).length → ℚ) (positive : ∀ i, 0 ≤ coeff i) :
    combined rows (zeroHead (mix (reduce rows) coeff)) := by
  classical
  have existsLift (i : Fin (reduce rows).length) :
      combined rows (zeroHead ((reduce rows).get i)) := projection_combined rows (List.get_mem ..)
  choose matrix nonnegative lifted using existsLift
  let weight (i : Fin rows.length) : ℚ := ∑ j, coeff j*matrix j i
  refine ⟨weight,fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (positive j) (nonnegative j i)),?_⟩
  have mix_prod (data : Fin rows.length → ℚ) :
      (∑ i, weight i*data i) = ∑ j, coeff j*∑ i, matrix j i*data i := by
    simp only [weight,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  apply row_eq
  · intro i
    have known (j : Fin (reduce rows).length) :
        (∑ k, matrix j k*(rows.get k).coeff i) = (zeroHead ((reduce rows).get j)).coeff i :=
      congrArg (fun (r : Row (n+1)) => r.coeff i) (lifted j)
    change (∑ j, weight j*(rows.get j).coeff i) = _
    rw [mix_prod]
    simp only [known]
    cases i using Fin.cases with
    | zero => simp [zeroHead]
    | succ i => rfl
  · have known (j : Fin (reduce rows).length) :
        (∑ k, matrix j k*(rows.get k).constant) = ((reduce rows).get j).constant :=
      congrArg Row.constant (lifted j)
    change (∑ j, weight j*(rows.get j).constant) = _
    rw [mix_prod]
    simp only [known]
    rfl

private theorem infeasible_combination (n : ℕ) (rows : List (Row n)) (failed : solve n rows = none) :
    ∃ r, combined rows r ∧ (∀ i, r.coeff i = 0) ∧ r.constant < 0 := by
  induction n with
  | zero =>
    rw [RationalFourierMotzkin.solve_zero] at failed
    have missing : (rows.all fun r => decide (0 ≤ r.constant)) = false := by
      by_contra notFalse
      have present := Bool.eq_true_of_ne_false notFalse
      simp [present] at failed
    have existsNegative : ∃ r ∈ rows, r.constant < 0 := by
      simpa [List.all_eq_false] using missing
    obtain ⟨r,member,below⟩ := existsNegative
    exact ⟨r,combined_row member,fun i => Fin.elim0 i,below⟩
  | succ n ih =>
    have failedTail : solve n (reduce rows) = none := by
      rw [RationalFourierMotzkin.solve_step] at failed
      exact Option.map_eq_none_iff.mp failed
    obtain ⟨r,⟨weights,positive,same⟩,zero,below⟩ := ih (reduce rows) failedTail
    have combinedLift := projection_certificate rows weights positive
    rw [same] at combinedLift
    refine ⟨zeroHead r,combinedLift,fun i => ?_,below⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact zero i

theorem dual_complete {n : ℕ} (rows : List (Row n)) (failed : solve n rows = none) :
    ∃ weights : Fin rows.length → ℚ, RationalLPCertificate.dual rows weights = true := by
  obtain ⟨r,⟨weights,positive,rfl⟩,zero,below⟩ := infeasible_combination n rows failed
  refine ⟨weights,?_⟩
  unfold RationalLPCertificate.dual
  exact decide_eq_true ⟨positive,zero,below⟩

theorem dual_iff_infeasible {n : ℕ} (rows : List (Row n)) :
    (∃ weights : Fin rows.length → ℚ, RationalLPCertificate.dual rows weights = true) ↔
      solve n rows = none := by
  constructor
  · rintro ⟨weights,accepted⟩
    cases found : solve n rows with
    | none => rfl
    | some x =>
      have rejected := RationalLPCertificate.dual_rejects rows weights accepted
      rw [found] at rejected
      contradiction
  · exact dual_complete rows

theorem dual_sound_over {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ)
    (accepted : RationalLPCertificate.dual rows weights = true) (x : Fin n → K) :
    ¬ RationalFourierMotzkin.Satisfies rows x := by
  intro satisfies
  have ready := RationalFourierMotzkin.solve_complete rows x satisfies
  rw [RationalLPCertificate.dual_rejects rows weights accepted] at ready
  contradiction

end DirectedFlowCutGap.RationalLPDualComplete
