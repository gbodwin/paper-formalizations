import LightEFTSpanners.CorrectedOrderedPacking
import LightEFTSpanners.CorrectedRuntimePolynomialGuarantees

/-! Accuracy, correctness and competitive lightness for the actual reached
states in a certified input order. The count, and only the count, is
transported by permutation. -/
namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset FiniteProbability LightSpanners
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem ordered_inaccurate_probability (G Q : SimpleGraph V) (w : Sym2 V → ℝ)
    (t : ℝ) (q f h s : ℕ) (hf : 2≤f) (hQ : IsFTConnectivityPreserver G Q q)
    (F : Fin (q+1) → SimpleGraph V) {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l) :
    (executionLaw (V:=V) (J:=ForestComponentIndex F) f hf
      (polynomialRepetitions (Fintype.card V) s) l).prob (fun a =>
        ¬AccurateTrace Q.edgeFinset w t f (componentEligible univ F) (componentHost F)
          (assignmentTape a) h l) ≤ ((Fintype.card V:ℝ)^s)⁻¹ := by
  classical
  by_cases hn : 2≤Fintype.card V
  · have hh := execution_inaccurate_probability Q.edgeFinset w t f hf
      (polynomialRepetitions (Fintype.card V) s) (polynomialRepetitions_pos _ _)
      (componentEligible univ F) (componentHost F) h l hl.nodup
    have hcount : ((l.map (fun e => (componentEligible univ F e).card)).sum:ℝ) ≤
        (Fintype.card V:ℝ)^4 := by
      rw [(hl.perm.map (fun e => (componentEligible univ F e).card)).sum_eq]
      exact_mod_cast constructed_query_count_le G Q w q hQ F
    exact hh.trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans
      (exponential_union_bound _ s _ hn (polynomialRepetitions_bound _ _)))
  · have he := preserver_eq_at_large_budget hQ (by omega)
    have hi : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e hem
      have hh := (hl.mem e).mp hem
      rw [he] at hh
      exact hh.2 hh.1
    subst l
    simp only [executionLaw,Law.prob_pure,AccurateTrace,not_true_eq_false,ite_false]
    positivity

omit [DecidableEq V] in
/-- Dividing by an attained optimum requires a separate zero-weight case. -/
theorem charge_ratio {H Q R : SimpleGraph V} {w : Sym2 V → ℝ}
    {L : ℝ} {f h : ℕ} (hw : ∀ e, 0 ≤ w e) (hL : 0 ≤ L)
    (happrox : totalWeight Q w ≤ 2*totalWeight R w)
    (hweight : totalWeight H w ≤ (1+128*(f:ℝ)*L/h)*totalWeight Q w) :
    competitiveLightness H R w ≤ 2+256*(f:ℝ)*L/h := by
  by_cases hz : totalWeight R w=0
  · simp only [competitiveLightness,hz,div_zero]
    positivity
  · have hn : 0≤totalWeight R w := by
      unfold totalWeight
      exact sum_nonneg (fun e _ => hw e)
    have hp : 0<totalWeight R w := lt_of_le_of_ne hn (Ne.symm hz)
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (1+128*(f:ℝ)*L/h)*totalWeight Q w := hweight
      _ ≤ (1+128*(f:ℝ)*L/h)*(2*totalWeight R w) :=
        mul_le_mul_of_nonneg_left happrox (by positivity)
      _ = _ := by ring

end LightEFTSpanners.CorrectedVoting

namespace LightEFTSpanners.CorrectedRuntime
open SimpleGraph Finset FiniteProbability LightSpanners
variable {n : ℕ}
attribute [local instance] Classical.propDecidable

/-- Measured execution for a specific packing and a specific list. The
probability event is on this same order, without an assumption that tie
permutations leave the output unchanged. -/
theorem ordered_measured (G Q R : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℚ)
    (q f h k s : ℕ) (eps : ℚ) (hQ : IsFTConnectivityPreserver G Q q)
    (happrox : totalWeight Q (fun e => (w e:ℝ)) ≤ 2*totalWeight R (fun e => (w e:ℝ)))
    (hbudget : 2*f+h≤q+1) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e)
    {l : List (Sym2 (Fin n))} (hl : Raw.Schedule G Q (fun e => (w e:ℝ)) l)
    {F : Fin (q+1) → SimpleGraph (Fin n)} (hp : CorrectedVoting.Packing G Q F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    (CorrectedVoting.executionLaw (V:=Fin n) (J:=ForestComponentIndex F) f hf
      (CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s) l).prob (fun a =>
        let z := CorrectedExecution.edgesWork indices Q.edgeFinset w hw
          (paperStretch eps k) (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) (CorrectedVoting.assignmentTape a) h l
        ¬(IsEFTSpanner G (edgeGraph z.1) (fun e => (w e:ℝ)) (paperStretch eps k:ℝ) f ∧
          competitiveLightness (edgeGraph z.1) R (fun e => (w e:ℝ)) ≤
            2+256*(f:ℝ)*extremalLightness n ((paperStretch eps k:ℝ)+1)/h ∧
          z.2 ≤ 1+l.length*(indices.length*(CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s*
            (distanceBudget n+2)+5)+4))) ≤ ((n:ℝ)^s)⁻¹ := by
  let wr : Sym2 (Fin n) → ℝ := fun e => (w e:ℝ)
  have hwR : ∀ e, 0 ≤ wr e := fun e => by change 0 ≤ (w e:ℝ); exact_mod_cast hw e
  have hwposR : ∀ e∈G.edgeSet, 0 < wr e := fun e he => by
    change 0 < (w e:ℝ)
    exact_mod_cast hwpos e he
  have hepsR : 0 < (eps:ℝ) := by exact_mod_cast heps
  have hb := CorrectedVoting.ordered_inaccurate_probability G Q wr
    ((1+(eps:ℝ))*(2*k-1)) q f h s hf hQ F hl
  simp only [Fintype.card_fin] at hb
  apply (Law.prob_mono _ ?_).trans hb
  intro a hbad hacc
  apply hbad
  obtain ⟨he,hcost⟩ := CorrectedExecution.assignment_run_spec indices Q.edgeFinset
    w hw (paperStretch eps k) (CorrectedVoting.componentEligible univ F)
    (CorrectedVoting.componentHost F) (CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s) a h l hi
  obtain ⟨hsp,hwt⟩ := CorrectedVoting.ordered_good hQ hp hbudget wr eps k
    hf hh hk hepsR hwR hwposR hl (CorrectedVoting.assignmentTape a) hacc
  simp only [Fintype.card_fin] at hwt
  refine ⟨?_,?_,hcost⟩
  · rw [he,paperStretch_cast]
    exact hsp
  · rw [he,paperStretch_cast]
    exact CorrectedVoting.charge_ratio hwR
      (extremalLightness_nonneg n (actual_threshold_gt_two hepsR hk)) happrox hwt

end LightEFTSpanners.CorrectedRuntime
