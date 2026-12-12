import DirectedFlowCutGap.RationalLeastFactorBuild
import DirectedFlowCutGap.MeasuredWeightedCertificateCut

/-! Draw a cut from the checked certificate produced from an original rational graph. -/
namespace DirectedFlowCutGap.RationalLeastFactorLiteralDraw

open BinaryArithmetic
open BinaryRational (Fraction decode)
open RawNonnegativeRational (Code)
open RationalLeastFactorBuild (Certificate)
open CompactExactCutLaw (Edge)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)

private def fraction (q : Code) : Fraction :=
  ⟨q.num.bits,q.den.bits,by simpa only [value_bits] using q.positive_den⟩

private theorem decode_fraction (q : Code) : decode (fraction q) = q := by
  cases q
  simp [fraction,decode,value_bits]

private def store {C : Type} (table : List (C × Code)) : List (Bits × Fraction) :=
  table.zipIdx.map fun (item,i) => (i.bits,fraction item.2)

private def get {C : Type} (table : List (C × Code)) (fallback : C) (label : ℕ) : C :=
  ((table[label]?).map Prod.fst).getD fallback

private theorem interpreted {C : Type} (table : List (C × Code)) (fallback : C) :
    (BinaryWeightedMasses.sourceMeaning (store table)).map
      (fun entry => (get table fallback entry.1,entry.2)) = table := by
  apply List.ext_getElem
  · simp [BinaryWeightedMasses.sourceMeaning,store]
  · intro i hLeft hTable
    simp only [List.getElem_map,BinaryWeightedMasses.sourceMeaning,store,List.getElem_zipIdx,
      Nat.zero_add,value_bits,decode_fraction,get,List.getElem?_eq_getElem hTable,Option.map_some,
      Option.getD_some]

private def data {n : ℕ} (cert : Certificate n) : List (Finset (Edge n) × Code) :=
  RationalUpperFactorDraw.data cert.upper.cut cert.upper.mass

def tapeBudget {n : ℕ} (cert : Certificate n) (fuel : Bits) : ℕ :=
  FairBitWords.width (value (BinaryWeightedMasses.encode (store (data cert))).denominator) * value fuel

private theorem store_label_width {C : Type} (table : List (C × Code)) (entry : Bits × Fraction)
    (member : entry ∈ store table) : entry.1.length ≤ table.length.size := by
  obtain ⟨⟨item,i⟩,listed,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,within,got⟩ := List.mem_iff_getElem.mp listed
  have index : j = i := by
    have fields := congrArg Prod.snd ((List.getElem_zipIdx within).symm.trans got)
    simpa only [Nat.zero_add] using fields
  have bound : j < table.length := by simpa only [List.length_zipIdx] using within
  change i.bits.length ≤ table.length.size
  rw [← index,Nat.size_eq_bits_len]
  exact Nat.size_le_size (Nat.le_of_lt bound)

private theorem fraction_width {C : Type} (table : List (C × Code)) (B : ℕ)
    (widths : ∀ entry ∈ table, entry.2.num.bits.length ≤ B ∧ entry.2.den.bits.length ≤ B)
    (entry : Bits × Fraction) (member : entry ∈ store table) :
    entry.2.num.length ≤ B ∧ entry.2.den.length ≤ B := by
  obtain ⟨⟨item,i⟩,listed,rfl⟩ := List.mem_map.mp member
  have count : item ∈ table := by
    rw [← List.zipIdx_map_fst 0 table]
    exact List.mem_map.mpr ⟨(item,i),listed,rfl⟩
  exact widths item count

/-- This projects only the recorded tape and binary arithmetic work on the stored ticket table. -/
def recordedTicketWork {n : ℕ} (cert : Certificate n) (fuel tape : Bits) : ℕ :=
  (MeasuredWeightedTicketDraw.draw (store (data cert)) fuel tape).steps

theorem recordedTicketWork_bound {n : ℕ} (cert : Certificate n) (fuel tape : Bits) (B : ℕ)
    (widths : ∀ entry ∈ RationalUpperFactorDraw.data cert.upper.cut cert.upper.mass,
      entry.2.num.bits.length ≤ B ∧ entry.2.den.bits.length ≤ B) :
    let H := cert.upper.size*B+1
    recordedTicketWork cert fuel tape ≤
      (cert.upper.size+1)^2*(512*(H+1)^2+16) +
        BinaryRejectionAttempt.tapeBudget (value fuel) H fuel.length +
          cert.upper.size*(160*(H+1)+4*cert.upper.size.size+16)+9 := by
  let table := data cert
  have sized : table.length = cert.upper.size := by simp [table,data,RationalUpperFactorDraw.data]
  have stored : (store table).length = cert.upper.size := by simp [store,sized]
  have labels (entry : Bits × Fraction) (member : entry ∈ store table) :
      entry.1.length ≤ cert.upper.size.size := by
    simpa only [sized] using store_label_width table entry member
  have cost := MeasuredWeightedTicketDraw.draw_paid_by_trials
    (store table) fuel tape B cert.upper.size.size (fraction_width table B widths) labels
  simpa only [recordedTicketWork,stored] using cost

theorem tapeBudget_le {n : ℕ} (cert : Certificate n) (fuel : Bits) (B : ℕ)
    (widths : ∀ entry ∈ RationalUpperFactorDraw.data cert.upper.cut cert.upper.mass,
      entry.2.num.bits.length ≤ B ∧ entry.2.den.bits.length ≤ B) :
    tapeBudget cert fuel ≤ (cert.upper.size*B+1)*value fuel := by
  let masses := store (data cert)
  have storedWidth := fraction_width (data cert) B widths
  have width := (BinaryWeightedMasses.encode_width masses B storedWidth).1
  have sized : masses.length = cert.upper.size := by simp [masses,store,data,RationalUpperFactorDraw.data]
  have fit : FairBitWords.width (value (BinaryWeightedMasses.encode masses).denominator) ≤ cert.upper.size*B+1 := by
    rw [← BinaryBoundedSampler.size_eq_width (MeasuredWeightedTicketDraw.denominator_positive masses)]
    exact (Nat.size_le.mpr (value_lt _)).trans (by simpa only [sized] using width)
  exact Nat.mul_le_mul_right _ fit

theorem computed_tapeBudget_le {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n)
    (fuel : Bits) (B : ℕ) (built : RationalLeastFactorBuild.build A w = some cert)
    (widths : ∀ entry ∈ RationalUpperFactorDraw.data cert.upper.cut cert.upper.mass,
      entry.2.num.bits.length ≤ B ∧ entry.2.den.bits.length ≤ B) :
    tapeBudget cert fuel ≤ ((RationalExactEdgeOracle.arcSet A).card.succ*B+1)*value fuel := by
  have size := (RationalLeastFactorBuild.build_spec A w built).2
  exact (tapeBudget_le cert fuel B widths).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right B size) 1))

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) (fuel tape : Bits) :
    Option (Finset (Edge n)) :=
  MeasuredWeightedCertificateCut.drawChecked A w cert.factor cert.upper.cut cert.upper.mass
    (store (data cert)) (get (data cert) ∅) fuel tape

def execute {n : ℕ} (A : Adjacency n) (w : Weights n) (fuel tape : Bits) : Option (Finset (Edge n)) :=
  (RationalLeastFactorBuild.build A w).bind fun cert => draw A w cert fuel tape

private theorem checked_upper {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n)
    (checked : cert.check A w = true) :
    RationalUpperFactorCertificate.check A w cert.factor cert.upper.cut cert.upper.mass = true := by
  unfold Certificate.check at checked
  cases guard : cert.lower with
  | none =>
    rw [guard] at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    exact checked.1
  | some pair =>
    obtain ⟨p,tree⟩ := pair
    rw [guard] at checked
    simp only [EdgeFactorRefutation.checkLeast,Bool.and_eq_true] at checked
    exact checked.1

private theorem choose_mem (xs : List (ℕ × ℕ)) (ticket label : ℕ)
    (found : IntegerWeightedChoice.choose xs ticket = some label) : label ∈ xs.map Prod.fst := by
  induction xs generalizing ticket with
  | nil => simp [IntegerWeightedChoice.choose] at found
  | cons x xs ih =>
    rcases x with ⟨name,weight⟩
    by_cases within : ticket < weight
    · have same : name = label := by simpa [IntegerWeightedChoice.choose,within] using found
      exact List.mem_cons.mpr (Or.inl same.symm)
    · exact List.mem_cons.mpr (Or.inr (ih _ (by simpa [IntegerWeightedChoice.choose,within] using found)))

private theorem output_mem (xs : List (Bits × Fraction)) (fuel tape : Bits) (label : ℕ)
    (found : MeasuredWeightedTicketDrawLaw.outputValue xs fuel tape = some label) :
    label ∈ (BinaryWeightedMasses.sourceMeaning xs).map Prod.fst := by
  have selected := (MeasuredWeightedTicketDraw.draw_selects xs fuel tape).symm.trans found
  let packed := BinaryWeightedMasses.encode xs
  let run := BinaryRejectionAttempt.run packed.denominator (MeasuredWeightedTicketDraw.denominator_positive xs) fuel tape
  change (run.sample.bind _) = some label at selected
  cases reached : run.sample with
  | none => simp [reached] at selected
  | some trial =>
    by_cases failed : trial.failed = true
    · simp [reached,failed] at selected
    · simp only [reached,Option.bind_some,failed] at selected
      rw [← RawWeightedMasses.encode_labels]
      exact choose_mem _ _ _ selected

theorem execute_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (fuel tape : Bits) (C : Finset (Edge n))
    (found : execute A w fuel tape = some C) :
    C ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) C (edgeThresholdDemands (graph A) (weights w)) := by
  unfold execute at found
  cases built : RationalLeastFactorBuild.build A w with
  | none => simp [built] at found
  | some cert =>
    have good := checked_upper A w cert (RationalLeastFactorBuild.build_spec A w built).1
    let table := data cert
    let xs := store table
    let labelCut := get table ∅
    have matchTable : (BinaryWeightedMasses.sourceMeaning xs).map
        (fun entry => (labelCut entry.1,entry.2)) = table := interpreted table ∅
    have draws : draw A w cert fuel tape =
        (MeasuredWeightedTicketDrawLaw.outputValue xs fuel tape).map labelCut := by
      change (if RationalUpperFactorCertificate.check A w cert.factor cert.upper.cut cert.upper.mass &&
        decide ((BinaryWeightedMasses.sourceMeaning xs).map
          (fun entry => (labelCut entry.1,entry.2)) = table) then
            (MeasuredWeightedTicketDrawLaw.outputValue xs fuel tape).map labelCut else none) = _
      simp [good,matchTable]
    rw [built,Option.bind_some,draws] at found
    cases returned : MeasuredWeightedTicketDrawLaw.outputValue xs fuel tape with
    | none => simp [returned] at found
    | some label =>
      have same : labelCut label = C := by simpa [returned] using found
      have member := output_mem xs fuel tape label returned
      obtain ⟨entry,inside,code⟩ := List.mem_map.mp member
      have stored : (C,entry.2) ∈ table := by
        rw [← matchTable]
        exact List.mem_map.mpr ⟨entry,inside,by simp only [code,same]⟩
      simp only [table,data,RationalUpperFactorDraw.data,List.mem_ofFn] at stored
      obtain ⟨i,entryEq⟩ := stored
      have cutEq : cert.upper.cut i = C := congrArg Prod.fst entryEq
      obtain ⟨_,valid,_,_,_⟩ := of_decide_eq_true good
      have cutValid := (RationalExactEdgeOracle.checkDemandCut_original_iff A w (cert.upper.cut i)).mp (valid i)
      rw [← cutEq]
      exact ⟨cutValid.1,fun s t h => cutValid.2 s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mpr h)⟩

noncomputable section

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) (fuel : Bits)
    (q : ℕ) (enough : tapeBudget cert fuel ≤ q) (checked : cert.check A w = true) :
    (EncodedSolverBits.fairTape q).map (draw A w cert fuel) =
      RationalUpperFactorDraw.law A w cert.factor (value fuel) cert.upper.cut cert.upper.mass :=
  MeasuredWeightedCertificateCut.drawChecked_law A w cert.factor cert.upper.cut cert.upper.mass
    (store (data cert)) (get (data cert) ∅) fuel q
    (interpreted (data cert) ∅) enough (checked_upper A w cert checked)

theorem execute_law {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) (fuel : Bits)
    (q : ℕ) (enough : tapeBudget cert fuel ≤ q) (built : RationalLeastFactorBuild.build A w = some cert) :
    (EncodedSolverBits.fairTape q).map (execute A w fuel) =
      RationalUpperFactorDraw.law A w (RationalInstanceEdgeFactor.least A w)
        (value fuel) cert.upper.cut cert.upper.mass := by
  have accepted := (RationalLeastFactorBuild.build_spec A w built).1
  have same := RationalLeastFactorBuild.check_sound A w cert accepted
  have pointwise : execute A w fuel = draw A w cert fuel := by
    funext tape
    simp [execute,built]
  rw [pointwise,draw_law A w cert fuel q enough accepted,← same]

theorem execute_marginal {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) (fuel : Bits)
    (q : ℕ) (enough : tapeBudget cert fuel ≤ q) (built : RationalLeastFactorBuild.build A w = some cert)
    (e : Edge n) :
    FiniteAmplification.probability ((EncodedSolverBits.fairTape q).map (execute A w fuel))
      (fun x => x.any (fun C => decide (e ∈ C)) = true) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
  have accepted := (RationalLeastFactorBuild.build_spec A w built).1
  have same := RationalLeastFactorBuild.check_sound A w cert accepted
  have atMost := RationalInstanceEdgeFactor.least_le_original_factor A w
  rw [execute_law A w cert fuel q enough built,← same]
  apply (RationalUpperFactorDraw.marginal A w cert.factor (value fuel) cert.upper.cut cert.upper.mass
    (checked_upper A w cert accepted) e).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (same.symm ▸ atMost : cert.factor ≤ _)

theorem execute_success_lower {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) (fuel : Bits)
    (q : ℕ) (enough : tapeBudget cert fuel ≤ q) (built : RationalLeastFactorBuild.build A w = some cert) :
    1 - ((1 : ℝ)/2)^value fuel ≤
      FiniteAmplification.probability ((EncodedSolverBits.fairTape q).map (execute A w fuel))
        (fun output => output.isSome = true) := by
  have accepted := (RationalLeastFactorBuild.build_spec A w built).1
  have same := RationalLeastFactorBuild.check_sound A w cert accepted
  have upper := checked_upper A w cert accepted
  have positive := RationalUpperFactorDraw.tickets_positive A w cert.factor cert.upper.cut cert.upper.mass upper
  rw [execute_law A w cert fuel q enough built,← same,
    RationalUpperFactorDraw.success_probability A w cert.factor (value fuel) cert.upper.cut cert.upper.mass upper]
  exact sub_le_sub_left (BoundedBitRejection.law_failure_le positive (value fuel)) 1

end
end DirectedFlowCutGap.RationalLeastFactorLiteralDraw
