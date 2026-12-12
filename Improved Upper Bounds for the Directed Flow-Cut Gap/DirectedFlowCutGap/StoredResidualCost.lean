import DirectedFlowCutGap.StoredResidualLength

/-! The new draw incurs only a polynomial additive cost over forward
search. In particular, the coefficient of the exponential term is unchanged. -/
namespace DirectedFlowCutGap.StoredResidualCost
open BinaryArithmetic (Bits)
open Polynomial
open PhysicalIntegerRoundingCost (eval_mono)
open StoredResidualFrames (fee fee_eval width width_eval)
open StoredResidualWire (Covers draw cuts_spec limit)
open MeasuredAutomaticDraw (chargePolynomial)
open ForwardFactorScan (solve)

noncomputable def extra (p : Polynomial ℕ) : Polynomial ℕ :=
  let L := chargePolynomial
  4+L*(fee X+8)+(p.comp (L*(1+width X))+(2*width X+1)+8)+8

theorem extra_eval (p : Polynomial ℕ) (x : ℕ) :
    (extra p).eval x = limit p x (chargePolynomial.eval x) := by
  simp only [extra,limit,eval_add,eval_mul,eval_ofNat,eval_one,eval_comp,fee_eval,width_eval,eval_X]

theorem limit_mono (p : Polynomial ℕ) {n m k j : ℕ} (dim : n ≤ m) (rows : k ≤ j) :
    limit p n k ≤ limit p m j := by
  have w : width n ≤ width m := by unfold width; gcongr
  have f : fee n ≤ fee m := Nat.add_le_add_right (Nat.add_le_add
    (SelectedResidualMask.budget_mono dim) (MeasuredPairedOutputCodec.budget_mono dim)) 2
  have q := eval_mono p (Nat.mul_le_mul rows (Nat.add_le_add_left w 1))
  unfold limit
  gcongr

theorem draw_paid {p : Polynomial ℕ} (cover : Covers p) (source tape : Bits) :
    (draw source tape).2 ≤ (ForwardFactorDraw.draw source tape).2+(extra p).eval source.length := by
  simp only [draw,ForwardFactorDraw.draw]
  cases found : (solve source).1 with
  | none => exact Nat.le_add_right _ _
  | some result =>
    obtain ⟨n,a,paid,xs⟩ := result
    obtain ⟨dim,rows⟩ := StoredResidualLength.bounds found
    have price := ((cuts_spec cover paid xs tape).2.trans
      (limit_mono p dim rows)).trans_eq (extra_eval p source.length).symm
    dsimp only
    omega

open PrunedSourceBudget (base perTree exponent)
open PrunedSearchSupport (support)
open RowPreparationBound (overhead)
open MeasuredRoundTrial (polynomial)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

noncomputable def common (p : Polynomial ℕ) :=
  base+overhead+polynomial+DeferredLiftDraw.extra+ForwardFactorBudget.polynomial+extra p

theorem draw_bound : ∃ q : Polynomial ℕ, ∀ source tape,
    (draw source tape).2 ≤ q.eval source.length+2^(exponent source)*perTree.eval source.length := by
  obtain ⟨p,cover⟩ := StoredFamilyDraw.draw_polynomial
  refine ⟨common p,fun source tape => ?_⟩
  rw [common,eval_add]
  have prev := ForwardFactorDraw.draw_bound source tape
  have cost := draw_paid cover source tape
  omega

theorem draw_support : ∃ q : Polynomial ℕ, ∀ {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n},
    MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ → ∀ tape,
    (draw source tape).2 ≤ q.eval source.length+2^((support A w).card+1)*perTree.eval source.length := by
  obtain ⟨q,bound⟩ := draw_bound
  exact ⟨q,fun {_ _ _ _} parsed tape => (bound _ tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (PrunedSourceBudget.support_bound parsed))) _)⟩

theorem draw_log (k : ℕ) : ∃ q : Polynomial ℕ, ∀ {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n},
    MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
    (support A w).card ≤ k*(source.length+1).log2 → ∀ tape, (draw source tape).2 ≤ q.eval source.length := by
  obtain ⟨p,cover⟩ := StoredFamilyDraw.draw_polynomial
  refine ⟨base+MeasuredLogSearch.treeCap k*perTree+overhead+polynomial+DeferredLiftDraw.extra+
    ForwardFactorBudget.polynomial+extra p,fun {source n A w} parsed few tape => ?_⟩
  rw [eval_add]
  exact (draw_paid cover source tape).trans (Nat.add_le_add_right (ForwardFactorDraw.draw_log parsed tape k few) _)

end DirectedFlowCutGap.StoredResidualCost
