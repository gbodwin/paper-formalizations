import DirectedFlowCutGap.SelectedSortedResidualLift
import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.CheckedHeavyCutoff
import DirectedFlowCutGap.MeasuredResidualLift
import DirectedFlowCutGap.CheckedQuotaMass

/-! Measure the original budget check, reached residual mask, sorted
residual draw, and selected cut lift on the original graph-frame entry. -/
namespace DirectedFlowCutGap.MeasuredSortedPaidResidual

open scoped NNRat
open BinaryArithmetic (Bits lessEqual value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction decode StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge arcSet)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open MeasuredCommonArcs (maskSupport)

private def sixteenth : Fraction := ⟨[true], [false,false,false,false,true], by decide⟩

private theorem sixteenth_value : (decode sixteenth).value = (1/16 : ℚ≥0) := by rfl

private theorem paid_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    MeasuredHeavyMask.atThreshold A w sixteenth = SortedHeavyResidual.paidArcs A w := by
  simp only [MeasuredHeavyMask.atThreshold, SortedHeavyResidual.paidArcs, sixteenth_value]

private def guard {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Bool × Nat :=
  let total := CheckedQuotaMass.run A w fit
  let N := BinaryNaturalView.encode n
  let large := lessEqual [false,false,true] N.1
  let above := BinaryArithmetic.compare total.1.den total.1.num
  (large.1 && above.less, total.2 + N.2 + large.2 + above.steps + 6)

private def guardBudget (n arcs width : Nat) : Nat :=
  let m := n*n*(width+1)+1
  CheckedQuotaMass.budget n arcs width + 16*(width+1)^2 + 17*(width+4) + 16*(m+1) + 6

private theorem guard_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ((guard A w fit).1 = true ↔ 4 ≤ n ∧ 1 < originalTotal A w) ∧
      (guard A w fit).2 ≤ guardBudget n (arcSet A).card width := by
  let total := CheckedQuotaMass.run A w fit
  let N := BinaryNaturalView.encode n
  obtain ⟨exactMass, totalWidth, totalFee⟩ := CheckedQuotaMass.run_spec A w fit size
  have strict : (BinaryArithmetic.compare total.1.den total.1.num).less = true ↔ 1 < originalTotal A w := by
    rw [(BinaryArithmetic.compare_spec _ _).1, ← exactMass]
    change _ ↔ (1 : ℚ≥0) < (value total.1.num : ℚ≥0)/(value total.1.den : ℚ≥0)
    rw [lt_div_iff₀ (Nat.cast_pos.mpr total.1.den_pos), one_mul]
    norm_cast
  have large : (lessEqual [false,false,true] N.1).1 = true ↔ 4 ≤ n := by
    rw [(BinaryArithmetic.lessEqual_spec _ _).1, BinaryNaturalView.encode_value]
    rfl
  constructor
  · change ((lessEqual [false,false,true] N.1).1 &&
      (BinaryArithmetic.compare total.1.den total.1.num).less) = true ↔ _
    rw [Bool.and_eq_true, large, strict]
  · have coded := (BinaryNaturalView.encode_paid n).trans
      (show 16*(n.size+1)^2 ≤ 16*(width+1)^2 by gcongr)
    have widthN : N.1.length ≤ width := by
      simpa only [N, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using size
    have natFee := (BinaryArithmetic.lessEqual_spec [false,false,true] N.1).2
    have natMax : max [false,false,true].length N.1.length ≤ width+3 := by
      exact max_le (by simp) (by omega)
    have massFee := (BinaryArithmetic.compare_spec total.1.den total.1.num).2.2
    have massMax : max total.1.den.length total.1.num.length ≤ n*n*(width+1)+1 :=
      max_le totalWidth.2 totalWidth.1
    change total.2 + N.2 + (lessEqual [false,false,true] N.1).2 +
      (BinaryArithmetic.compare total.1.den total.1.num).steps + 6 ≤ _
    change total.2 ≤ _ at totalFee
    change N.2 ≤ _ at coded
    unfold guardBudget
    dsimp only
    omega

private def chargedJoin {n : Nat} (paid : Adjacency n) : Draw n → Draw n × Nat
  | none => (none, 3)
  | some ((none, fee), tape) => (some ((none, fee), tape), 3)
  | some ((some cut, fee), tape) =>
    let joined := MeasuredResidualLift.lift paid cut
    (some ((some joined.1, fee), tape), joined.2 + 3)

private theorem chargedJoin_value {n : Nat} (paid : Adjacency n) (drawn : Draw n) :
    (chargedJoin paid drawn).1 =
      drawn.map (fun ((cut, fee), tape) => ((cut.map (· ∪ maskSupport paid), fee), tape)) := by
  cases drawn with
  | none => rfl
  | some reached =>
    obtain ⟨⟨cut, fee⟩, tape⟩ := reached
    cases cut with
    | none => rfl
    | some cut =>
      simp only [chargedJoin, MeasuredResidualLift.lift_value, Option.map_some]

private theorem chargedJoin_paid {n : Nat} (paid : Adjacency n) (drawn : Draw n) :
    (chargedJoin paid drawn).2 ≤ MeasuredResidualLift.budgetAt n (n*n) + 3 := by
  cases drawn with
  | none => simp [chargedJoin]
  | some reached =>
    obtain ⟨⟨cut, fee⟩, tape⟩ := reached
    cases cut with
    | none => simp [chargedJoin]
    | some cut =>
      have cap : cut.card ≤ n*n := by
        simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ cut
      exact Nat.add_le_add_right (MeasuredResidualLift.lift_paid_at paid cut cap) 3

private def joinOption {n : Nat} (paid : Adjacency n) : Option (Draw n) → Option (Draw n) × Nat
  | none => (none, 3)
  | some reached =>
    let joined := chargedJoin paid reached
    (some joined.1, joined.2)

private theorem joinOption_value {n : Nat} (paid : Adjacency n) (reached : Option (Draw n)) :
    (joinOption paid reached).1 =
      reached.map (fun drawn => drawn.map (fun ((cut, fee), tape) =>
        ((cut.map (· ∪ maskSupport paid), fee), tape))) := by
  cases reached with
  | none => rfl
  | some drawn => exact congrArg some (chargedJoin_value paid drawn)

private theorem joinOption_paid {n : Nat} (paid : Adjacency n) (reached : Option (Draw n)) :
    (joinOption paid reached).2 ≤ MeasuredResidualLift.budgetAt n (n*n) + 3 := by
  cases reached with
  | none => simp [joinOption]
  | some drawn => exact chargedJoin_paid paid drawn

private def runWith {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (prepare : Unit → (Adjacency n × Adjacency n) × Nat)
    (sample : Adjacency n → Option (Draw n) × Nat) : Option (Draw n) × Nat :=
  let initial := guard A w fit
  if initial.1 then
    let paid := prepare ()
    let drawn := sample paid.1.2
    let result := joinOption paid.1.1 drawn.1
    (result.1, initial.2 + paid.2 + drawn.2 + result.2 + 7)
  else (none, initial.2 + 3)

private def budgetWith (n arcs width prepareBudget sampleBudget : Nat) : Nat :=
  guardBudget n arcs width + prepareBudget + sampleBudget + MeasuredResidualLift.budgetAt n (n*n) + 10

private theorem run_spec_with {n width : Nat} (A : Adjacency n) (w : Weights n)
    (trials : Nat) (tape : Bits) (positive : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (prepare : Unit → (Adjacency n × Adjacency n) × Nat)
    (sample : Adjacency n → Option (Draw n) × Nat) (prepareBudget sampleBudget : Nat)
    (prepared : maskSupport (prepare ()).1.1 = SortedHeavyResidual.paidArcs A w ∧
      (prepare ()).1.2 = SortedHeavyResidual.residual A w ∧ (prepare ()).2 ≤ prepareBudget)
    (sampled : ∀ (R : Adjacency n), (sample R).1 = LocalSpanDraw.drawSorted R w
      (AutomaticMeteredLabels.labels R) trials tape ∧ (sample R).2 ≤ sampleBudget) :
    (runWith A w fit prepare sample).1 = SortedHeavyResidual.draw A w trials tape ∧
      (runWith A w fit prepare sample).2 ≤ budgetWith n (arcSet A).card width prepareBudget sampleBudget := by
  let initial := guard A w fit
  let paid := prepare ()
  let drawn := sample paid.1.2
  let result := joinOption paid.1.1 drawn.1
  have checked := guard_spec A w size fit
  rw [← SortedHeavyResidual.selected_value A w trials tape positive size fit]
  let output : Option (Draw n) × Nat :=
    if initial.1 then (result.1, initial.2 + paid.2 + drawn.2 + result.2 + 7)
    else (none, initial.2 + 3)
  change output.1 = _ ∧ output.2 ≤ _
  dsimp only [output]
  by_cases band : 4 ≤ n ∧ 1 < originalTotal A w
  · have on : initial.1 = true := checked.1.mpr band
    obtain ⟨support, interpreted, maskFee⟩ := prepared
    change maskSupport paid.1.1 = _ at support
    change paid.1.2 = _ at interpreted
    have projection := joinOption_value paid.1.1 drawn.1
    have picked := sampled paid.1.2
    have drawFee : drawn.2 ≤ sampleBudget := picked.2
    have liftFee := joinOption_paid paid.1.1 drawn.1
    simp only [on, ite_true]
    refine ⟨?_, ?_⟩
    · rw [projection, support]
      have same : drawn.1 = (AutomaticSortedLabels.typedDraw paid.1.2 w trials tape positive fit).1 :=
        picked.1.trans (AutomaticSortedLabels.typed_spec paid.1.2 w trials tape positive size fit).1.symm
      rw [same, interpreted]
      unfold SortedHeavyResidual.selectedDraw
      rw [ite_eq_left band]
      rfl
    · have initialFee : initial.2 ≤ guardBudget n (arcSet A).card width := checked.2
      change paid.2 ≤ _ at maskFee
      change result.2 ≤ _ at liftFee
      unfold budgetWith
      omega
  · have off : initial.1 = false := Bool.eq_false_iff.mpr (fun yes => band (checked.1.mp yes))
    simp only [off, Bool.false_eq_true, ite_false, SortedHeavyResidual.selectedDraw, ite_eq_right band, true_and]
    have initialFee : initial.2 ≤ guardBudget n (arcSet A).card width := checked.2
    unfold budgetWith
    omega

def run {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (Draw n) × Nat :=
  runWith A w fit (fun () => MeasuredHeavyMask.scanAt A w sixteenth)
    (fun R => AutomaticSortedLabels.typedDraw R w trials tape positive fit)

def budget (n arcs width trials : Nat) : Nat :=
  budgetWith n arcs width (MeasuredHeavyMask.budgetAt n width 5)
    (AutomaticSortedLabels.typedBudget n width trials)

theorem run_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w trials tape positive fit).1 = SortedHeavyResidual.draw A w trials tape ∧
      (run A w trials tape positive fit).2 ≤ budget n (arcSet A).card width trials := by
  apply run_spec_with A w trials tape positive size fit _ _ _ _ ?_
    (fun R => AutomaticSortedLabels.typed_spec R w trials tape positive size fit)
  simpa only [paid_eq A w, SortedHeavyResidual.residual] using
    MeasuredHeavyMask.scan_spec_at A w sixteenth (show StoredBounded sixteenth 5 by constructor <;> decide) fit

def runChecked {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Option (Draw n) × Nat :=
  runWith A w fit (fun () => CheckedHeavyCutoff.scan A w sixteenth)
    (fun R => AutomaticSortedLabels.typedDrawChecked R w trials tape fit)

def budgetChecked (n arcs width trials : Nat) : Nat :=
  budgetWith n arcs width (CheckedHeavyCutoff.budget n width 5)
    (AutomaticSortedLabels.typedBudgetChecked n width trials)

theorem run_checked_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runChecked A w trials tape fit).1 = SortedHeavyResidual.draw A w trials tape ∧
      (runChecked A w trials tape fit).2 ≤ budgetChecked n (arcSet A).card width trials := by
  apply run_spec_with A w trials tape positive size fit _ _ _ _ ?_
    (fun R => AutomaticSortedLabels.typed_spec_checked R w trials tape positive size fit)
  simpa only [paid_eq A w, SortedHeavyResidual.residual] using
    CheckedHeavyCutoff.scan_spec A w sixteenth size (show StoredBounded sixteenth 5 by constructor <;> decide) fit

private theorem budgetWith_arc_mono {n a b width prepareBudget sampleBudget : Nat} (ordered : a ≤ b) :
    budgetWith n a width prepareBudget sampleBudget ≤ budgetWith n b width prepareBudget sampleBudget := by
  have mass := CheckedQuotaMass.budget_mono (n := n) (width := width) ordered
  unfold budgetWith guardBudget
  dsimp only
  omega

open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid)

private def fromParsed (source : Bits)
    (entry : ∀ {n}, (A : Adjacency n) → (w : Weights n) →
      (∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] (source.length+1)) → Option (Draw n) × Nat) :
    (parsed : Option (Σ n, Adjacency n × Weights n)) →
    (unpackPaid source).1 = parsed → Option (Σ n, Draw n) × Nat
  | none, _ => (none, (unpackPaid source).2 + 3)
  | some ⟨n, A, w⟩, parsed =>
    have original : unpack source = some ⟨n, A, w⟩ := (unpackPaid_value source).symm.trans parsed
    have fields := (MeasuredRescaleWire.unpack_fields original).2
    let reached := entry A w
      (fun e => BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _))
    (reached.1.map (fun draw => ⟨n, draw⟩), (unpackPaid source).2 + reached.2 + 4)

private def drawWith (source : Bits)
    (entry : ∀ {n}, (A : Adjacency n) → (w : Weights n) →
      (∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] (source.length+1)) → Option (Draw n) × Nat) :
    Option (Σ n, Draw n) × Nat :=
  fromParsed source entry (unpackPaid source).1 rfl

private def drawBudgetWith (n width solverBudget : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width + solverBudget + 4

private theorem drawWith_parsed (source : Bits)
    (entry : ∀ {n}, (A : Adjacency n) → (w : Weights n) →
      (∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] (source.length+1)) → Option (Draw n) × Nat)
    (parsed : Option (Σ n, Adjacency n × Weights n)) (known : (unpackPaid source).1 = parsed) :
    drawWith source entry = fromParsed source entry parsed known := by
  subst parsed
  rfl

private theorem draw_spec_with (source : Bits) (trials : Nat) (tape : Bits)
    (entry : ∀ {n}, (A : Adjacency n) → (w : Weights n) →
      (∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] (source.length+1)) → Option (Draw n) × Nat)
    (solverBudget : Nat → Nat → Nat)
    (work_mono : ∀ n {a b}, a ≤ b → solverBudget n a ≤ solverBudget n b)
    (sound : ∀ {n} (A : Adjacency n) (w : Weights n), n.size ≤ source.length+1 →
      ∀ fit, (entry A w fit).1 = SortedHeavyResidual.draw A w trials tape ∧
        (entry A w fit).2 ≤ solverBudget n (arcSet A).card) :
    (drawWith source entry).1 = SortedHeavyResidual.original source trials tape ∧
      let n := ((unpackPaid source).1.map Sigma.fst).getD 0
      (drawWith source entry).2 ≤ drawBudgetWith n source.length (solverBudget n (n*n)) := by
  have parsedFee := unpackPaid_paid source
  cases reading : (unpackPaid source).1 with
  | none =>
    have original := (unpackPaid_value source).symm.trans reading
    rw [drawWith_parsed source entry none reading]
    simp only [fromParsed, SortedHeavyResidual.original, original, Option.bind_none,
      Option.map_none, Option.getD_none]
    have paid : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
      simpa only [reading, Option.map_none, Option.getD_none] using parsedFee
    refine ⟨trivial, ?_⟩
    unfold drawBudgetWith
    omega
  | some packet =>
    obtain ⟨n, A, w⟩ := packet
    have original := (unpackPaid_value source).symm.trans reading
    rw [drawWith_parsed source entry _ reading]
    simp only [fromParsed, SortedHeavyResidual.original, original, Option.bind_some, Option.map_some, Option.getD_some]
    obtain ⟨dimension, fields⟩ := MeasuredRescaleWire.unpack_fields original
    have size : n.size ≤ source.length+1 :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    let fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
      fun e => BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
    let reached := entry A w fit
    obtain ⟨same, paid⟩ := sound A w size fit
    have arcs : (arcSet A).card ≤ n*n := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ (arcSet A)
    have cap := paid.trans (work_mono n arcs)
    have parsed : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length := by
      simpa only [reading, Option.map_some, Option.getD_some] using parsedFee
    refine ⟨?_, ?_⟩
    · exact congrArg (Option.map (fun r => (⟨n, r⟩ : Σ j, Draw j))) same
    · change (unpackPaid source).2 + reached.2 + 4 ≤ drawBudgetWith n source.length (solverBudget n (n*n))
      change reached.2 ≤ solverBudget n (n*n) at cap
      unfold drawBudgetWith
      omega

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  drawWith source (fun A w fit => run A w trials tape (Nat.succ_pos source.length) fit)

def drawBudget (n width trials : Nat) : Nat :=
  drawBudgetWith n width (budget n (n*n) (width+1) trials)

theorem draw_spec (source : Bits) (trials : Nat) (tape : Bits) :
    (draw source trials tape).1 = SortedHeavyResidual.original source trials tape ∧
      (draw source trials tape).2 ≤
        drawBudget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials :=
  draw_spec_with source trials tape _ (fun n arcs => budget n arcs (source.length+1) trials)
    (fun n _ _ ordered => budgetWith_arc_mono (n := n) ordered)
    (fun A w size fit => run_spec A w trials tape (Nat.succ_pos source.length) size fit)

def drawChecked (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  drawWith source (fun A w fit => runChecked A w trials tape fit)

def drawBudgetChecked (n width trials : Nat) : Nat :=
  drawBudgetWith n width (budgetChecked n (n*n) (width+1) trials)

theorem draw_checked_spec (source : Bits) (trials : Nat) (tape : Bits) :
    (drawChecked source trials tape).1 = SortedHeavyResidual.original source trials tape ∧
      (drawChecked source trials tape).2 ≤
        drawBudgetChecked (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials :=
  draw_spec_with source trials tape _ (fun n arcs => budgetChecked n arcs (source.length+1) trials)
    (fun n _ _ ordered => budgetWith_arc_mono (n := n) ordered)
    (fun A w size fit => run_checked_spec A w trials tape (Nat.succ_pos source.length) size fit)

open scoped NNReal ENNReal

theorem original_fair {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (positive : 0 < n) (checked : SortedHeavyResidual.accepted A w = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      LabelledSurplusDraw.observedCut
        (AutomaticSortedGuarantees.atOrder n (draw (MeasuredRescaleWire.encode A w) trials tape).1)
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (ExactFlowCutGap.efg n (totalEdgeWeight (BinaryFractionalWalkOracle.graph A)
          (RationalEdgeThresholds.weights w)) : ℝ) * (RationalEdgeThresholds.weights w e : ℝ) := by
  have same (tape : Bits) :=
    (draw_spec (MeasuredRescaleWire.encode A w) trials tape).1
  simpa only [same] using SortedHeavyResidual.original_fair positive A w trials checked

theorem original_fair_checked {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (positive : 0 < n) (checked : SortedHeavyResidual.accepted A w = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      LabelledSurplusDraw.observedCut
        (AutomaticSortedGuarantees.atOrder n (drawChecked (MeasuredRescaleWire.encode A w) trials tape).1)
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (ExactFlowCutGap.efg n (totalEdgeWeight (BinaryFractionalWalkOracle.graph A)
          (RationalEdgeThresholds.weights w)) : ℝ) * (RationalEdgeThresholds.weights w e : ℝ) := by
  have same (tape : Bits) :=
    (draw_checked_spec (MeasuredRescaleWire.encode A w) trials tape).1
  simpa only [same] using SortedHeavyResidual.original_fair positive A w trials checked

end DirectedFlowCutGap.MeasuredSortedPaidResidual
