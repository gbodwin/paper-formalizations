import DirectedFlowCutGap.AddressedResidualDefaultReadback
import DirectedFlowCutGap.RationalHorizonSourceBudget

/-! A fixed polynomial tape allocation for the literal default sampler. -/
namespace DirectedFlowCutGap.AddressedResidualDefaultTapeBudget

open scoped NNRat NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge arcSet)
open RationalWeakFamily (edgeRounds edgeMagnitude)
open AddressedResidualDefaultSampler (draw shortcut sampleBits sourceLaw)
open AddressedResidualDefaultReadback (literalLaw)
open RationalOriginalEdgeDefaultDraw (cutOutput)
open ExactFlowCutGap (efg)

def familyBudget (length : ℕ) : ℕ := RationalHorizonSourceBudget.budget length + 4*length + 3

def tapeBudget (length : ℕ) : ℕ := DefaultFamilySampler.tapeBudget (familyBudget length)

noncomputable def sourcePolynomial : Polynomial ℕ :=
  (RationalHorizonSourceBudget.sourcePolynomial + 4*Polynomial.X + 3 + 1)^2

theorem sourcePolynomial_eval (length : ℕ) : sourcePolynomial.eval length = (familyBudget length + 1)^2 := by
  simp only [sourcePolynomial, familyBudget, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X,
    RationalHorizonSourceBudget.sourcePolynomial_eval]

theorem tapeBudget_le_polynomial (length : ℕ) : tapeBudget length ≤ sourcePolynomial.eval length := by
  rw [sourcePolynomial_eval, pow_two]
  unfold tapeBudget DefaultFamilySampler.tapeBudget FairBitWords.width
  have width := Nat.add_le_add_right (Nat.log2_le_self (familyBudget length)) 1
  exact Nat.mul_le_mul width width

private theorem residual_length {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (RationalResidualGuardedEdgeFamily.cuts A w).length ≤ familyBudget source.length := by
  by_cases zero : n = 0
  · subst n
    have mass : originalTotal A w = 0 := by simp [originalTotal]
    simp [RationalResidualGuardedEdgeFamily.cuts, RationalResidualGuardedEdgeFamily.singleton, mass, familyBudget]
  have positive : 0 < n := by omega
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have scaleBound : n ≤ source.length*source.length :=
    (Nat.le_mul_of_pos_right n positive).trans (Nat.mul_le_mul dim dim)
  have regular : edgeRounds n (originalTotal A w) ≤ RationalHorizonSourceBudget.budget source.length := by
    have original : originalTotal A w ≤ 2*(n : ℚ≥0)*originalTotal A w + (n : ℚ≥0)^2 := by
      have one : (1 : ℚ≥0) ≤ (n : ℚ≥0) := by exact_mod_cast positive
      calc
        originalTotal A w = 1 * originalTotal A w := (one_mul _).symm
        _ ≤ (2*(n : ℚ≥0))*originalTotal A w :=
          mul_le_mul_of_nonneg_right (one.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
            (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have compared : edgeRounds n (originalTotal A w) ≤ RationalOriginalEdgeFamily.horizon A w (n : ℚ≥0) n := by
      unfold RationalOriginalEdgeFamily.horizon
      have magnitude : edgeMagnitude n (originalTotal A w) ≤
          edgeMagnitude n (2*(n : ℚ≥0)*originalTotal A w + (n : ℚ≥0)^2) := by
        unfold edgeMagnitude
        gcongr
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.ceil_mono magnitude))) 1
    exact compared.trans (RationalHorizonSourceBudget.horizon_le_source_budget_at_scale decoded le_rfl scaleBound)
  have derived : (RationalDerivedEdgeFamily.family A w).cuts.length ≤ RationalHorizonSourceBudget.budget source.length := by
    let factor := RationalInstanceEdgeFactor.least A w
    change (RationalOriginalEdgeFamily.adaptive A w (factor : ℚ≥0)).cuts.length ≤ _
    by_cases none : (factor : ℚ≥0) = 0
    · simp only [RationalOriginalEdgeFamily.adaptive, none, ite_true, List.length_singleton]
      exact (Nat.succ_le_of_lt (RationalWeakFamily.edgeRounds_pos n (originalTotal A w))).trans regular
    · rw [RationalOriginalEdgeFamily.adaptive, ite_eq_right none, RationalOriginalEdgeFamily.build_length]
      have factorBound : factor ≤ n := (RationalInstanceEdgeFactor.least_le_original_factor A w).trans
        ((ExactFlowCutGap.efg_le_path_length _ _).trans (Nat.sub_le _ _))
      have scale : RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0) ≤ source.length*source.length := by
        unfold RationalOriginalEdgeFamily.chooseScale
        split
        · exact scaleBound
        · apply max_le ((Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt positive)).trans scaleBound)
          refine (Finset.card_le_univ (arcSet A)).trans ?_
          simpa only [Edge, Fintype.card_prod, Fintype.card_fin] using Nat.mul_le_mul dim dim
      exact RationalHorizonSourceBudget.horizon_le_source_budget_at_scale decoded factorBound scale
  cases paid : RationalResidualGuardedEdgeFamily.singleton A w with
  | some cut =>
    simp only [RationalResidualGuardedEdgeFamily.cuts, paid, List.length_singleton]
    unfold familyBudget
    omega
  | none =>
    simp only [RationalResidualGuardedEdgeFamily.cuts, paid]
    have large := (RationalLargeBudgetEdgeFamily.family_length A w).2.trans regular
    have guarded : (RationalGuardedLargeBudgetEdgeFamily.family A w).cuts.length ≤
        RationalHorizonSourceBudget.budget source.length := by
      unfold RationalGuardedLargeBudgetEdgeFamily.family
      split
      · exact large
      · exact derived
    split <;> unfold familyBudget <;> omega

theorem cuts_length_le {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (RationalOriginalEdgeSampler.cuts A w).length ≤ familyBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  by_cases unit : 2 ≤ n ∧ originalTotal A w = 1
  · have len := (RationalOriginalEdgeSampler.cuts_unit A w unit.1 unit.2).2
    unfold familyBudget
    omega
  · by_cases near : 2 ≤ n ∧ RationalNearUnitEdgeFamily.NearBudget n (originalTotal A w)
    · have len := (RationalOriginalEdgeSampler.cuts_near A w near.1 (fun equal => unit ⟨near.1,equal⟩) near.2).2
      unfold familyBudget
      omega
    · rw [RationalOriginalEdgeSampler.cuts, ite_eq_right unit, ite_eq_right near]
      exact residual_length decoded

theorem sampleBits_le {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    sampleBits A w ≤ tapeBudget source.length := by
  have length := cuts_length_le decoded
  unfold sampleBits
  split
  · exact Nat.zero_le _
  · unfold tapeBudget DefaultFamilySampler.tapeBudget FairBitWords.width
    have width := Nat.add_le_add_right (Nat.log_mono_right (b := 2) length) 1
    simpa only [Nat.log2_eq_log_two] using Nat.mul_le_mul width width

theorem sourceLaw_eq_of_enough {source : Bits} {n count : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : sampleBits A w ≤ count) : sourceLaw n count source = sourceLaw n (sampleBits A w) source := by
  cases chosen : shortcut A w with
  | some cut =>
    have constant (tape : Bits) : cutOutput n (draw source tape) = some cut := by
      simp [draw, decoded, chosen, cutOutput]
    simp only [sourceLaw, constant]
    change (EncodedSolverBits.fairTape count).map (Function.const Bits (some cut)) =
      (EncodedSolverBits.fairTape (sampleBits A w)).map (Function.const Bits (some cut))
    simp only [PMF.map_const]
  | none =>
    let family := RationalOriginalEdgeSampler.cuts A w
    have positive := (RationalOriginalEdgeSampler.cuts_spec A w).1
    let tree := DefaultFamilySampler.choose family positive
    have value (tape : Bits) : cutOutput n (draw source tape) =
        (EncodedSolverBits.run tree tape).map (fun out => out.1.1) := by
      simp [draw, decoded, chosen, cutOutput, tree, family, DefaultFamilySampler.draw]
    have width : DefaultFamilySampler.tapeBudget family.length ≤ count := by
      simpa only [sampleBits, chosen, Option.isSome_none, Bool.false_eq_true, ite_false] using enough
    have fixed {bits : ℕ} (wide : DefaultFamilySampler.tapeBudget family.length ≤ bits) :
        (EncodedSolverBits.fairTape bits).map (fun tape => (EncodedSolverBits.run tree tape).map
          (fun out => out.1.1)) = (FiniteDrawTrees.ideal tree).map (fun out => some out.1) := by
      have capacity := FiniteDrawTrees.within_mono (DefaultFamilySampler.choose_within family positive) wide
      have law := EncodedSolverBits.run_fairTape capacity (DefaultFamilySampler.choose_binary family positive)
      have values := congrArg (fun p : PMF (Option (Finset (Edge n) × Bool)) => p.map (Option.map Prod.fst)) law
      simpa only [PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, tree] using values
    simp only [sourceLaw, value, sampleBits, chosen, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact (fixed width).trans (fixed le_rfl).symm

theorem literalLaw_at_source_budget {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let law := literalLaw n (tapeBudget source.length) source
    law none = 0 ∧ (∀ cut, some cut ∈ law.support → Good A w cut) ∧
      ∀ e, FiniteAmplification.probability law (fun out => out.elim False (fun cut => e ∈ cut)) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have lawEq : literalLaw n (tapeBudget source.length) source = literalLaw n (sampleBits A w) source := by
    rw [AddressedResidualDefaultReadback.literalLaw_eq, AddressedResidualDefaultReadback.literalLaw_eq]
    exact sourceLaw_eq_of_enough decoded (sampleBits_le decoded)
  have spec := AddressedResidualDefaultReadback.literalLaw_valid decoded
  exact ⟨lawEq.symm ▸ spec.1, fun _ support => AddressedResidualDefaultReadback.literalLaw_support_good decoded support,
    lawEq.symm ▸ spec.2⟩

end DirectedFlowCutGap.AddressedResidualDefaultTapeBudget
