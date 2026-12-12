import DirectedFlowCutGap.AddressedRationalCycleFamily
import DirectedFlowCutGap.MeasuredLiteralDefaultSampler
import DirectedFlowCutGap.RationalWeightedCycleWire

/-! Compose the graph frame, compact addressed family, finite-tape draw,
and literal output writer. The ledger includes their recorded work. -/
namespace DirectedFlowCutGap.AddressedRationalCycleWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open UniformCycleEdgeFactor (cycle)
open RationalWeightedCycleWire (ordered ordered_graph arcWeights arc_weights uniform_count)
open FiniteAmplification (probability)

private abbrev Cut (n : ℕ) := Finset (Fin n × Fin n)
private abbrev Result (n : ℕ) := (Cut n × Bool) × EncodedSolverBits.Tape

private def fields {n : ℕ} [NeZero n] (w : Weights n) : Vector BinaryRational.Fraction n :=
  Vector.ofFn fun i : Fin n => w[i.val][(i+1).val]

private theorem field_values {n : ℕ} [NeZero n] (w : Weights n) :
    RationalCycleIntegerPacking.weights (fields w) = arcWeights w := by
  funext i
  simp only [RationalCycleIntegerPacking.weights,fields,Vector.get_ofFn,arcWeights]

private def shapeCharge (n : ℕ) : ℕ := 4*n*n+4*n+8

def build : (n : ℕ) → Adjacency n → Weights n → Option (List (Cut n)) × ℕ
  | 0, _, _ => (none,1)
  | k+1, A, w =>
    if ordered A then
      let rendered := AddressedRationalCycleFamily.family (fields w)
      (some rendered.1,shapeCharge (k+1)+rendered.2)
    else (none,shapeCharge (k+1))

theorem build_sound {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (found : (build n A w).1 = some cuts) :
    (0 < cuts.length ∧ cuts.length ≤ 2*(n+1)) ∧
    (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e ∈ graphEdges (graph A), ((cuts.countP fun X => decide (e ∈ X)) : ℝ≥0)/cuts.length ≤ 4*weights w e := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [build] at found
    split at found
    · rename_i accepted
      cases found
      have shape := ordered_graph accepted
      have ⟨length, valid, margin⟩ := AddressedRationalCycleFamily.family_sound (fields w)
      rw [field_values] at valid margin
      have demandSet : edgeThresholdDemands (cycle (n+1)) (RationalWeightedCycleFamily.originalWeight (arcWeights w)) =
          edgeThresholdDemands (cycle (n+1)) (weights w) := by
        ext ⟨s,t⟩
        change (1 ≤ edgeDistance _ _ s t) ↔ (1 ≤ edgeDistance _ _ s t)
        rw [edgeDistance_congr_on_edges _ s t (arc_weights w)]
      rw [shape]
      refine ⟨length,?_,?_⟩
      · simpa only [demandSet] using valid
      · rintro ⟨s,t⟩ relevant
        have step : t = s+1 := (mem_graphEdges _ _).mp relevant
        subst t
        exact margin s
    · contradiction

theorem build_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (build n A w).2 ≤ shapeCharge n+AddressedRationalCycleFamily.budget n width := by
  cases n with
  | zero => simp only [build,shapeCharge,Nat.mul_zero,Nat.add_zero,Nat.zero_add]; omega
  | succ n =>
    simp only [build]
    split
    · exact Nat.add_le_add_left (AddressedRationalCycleFamily.family_paid (fields w) (fun i => by
        simpa only [fields,Vector.get_ofFn,BinaryRational.StoredBounded] using fits i (i+1))) _
    · exact Nat.le_add_right _ _

private def mask {n : ℕ} (cut : Cut n) : Adjacency n × ℕ :=
  MeasuredDirectDemandMask.table fun s t => (decide ((s,t) ∈ cut),2)

private theorem mask_eq {n : ℕ} (cut : Cut n) : (mask cut).1 = DirectDemandWire.mask cut := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [mask,MeasuredDirectDemandMask.table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  simp [DirectDemandWire.mask]

private def frame {n : ℕ} (answer : Result n) : Bits × ℕ :=
  let encodedMask := mask answer.1.1
  let encoded := MeasuredPairedOutputCodec.edge ⟨n,.cut encodedMask.1,answer.2.1⟩
  (encoded.1,encodedMask.2+encoded.2+2)

def drawCuts {n : ℕ} (cuts : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  if positive : 0 < cuts.length then
    let selected := MeasuredDefaultFamilySampler.draw cuts positive tape
    match selected.1 with
    | none => (none,selected.2+1)
    | some answer =>
      let encoded := frame answer
      (some encoded.1,selected.2+encoded.2+1)
  else (none,1)

private theorem drawCuts_value {n : ℕ} (cuts : List (Cut n)) (positive : 0 < cuts.length) (tape : Bits) :
    (drawCuts cuts tape).1 = (DefaultFamilySampler.draw cuts positive tape).map (fun answer => (frame answer).1) := by
  simp only [drawCuts,dite_eq_left positive,MeasuredDefaultFamilySampler.draw_eq]
  cases DefaultFamilySampler.draw cuts positive tape <;> rfl

def draw (source tape : Bits) : Option Bits × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+1)
  | some ⟨n,A,w⟩ =>
    let constructed := build n A w
    match constructed.1 with
    | none => (none,parsed.2+constructed.2+1)
    | some cuts =>
      let sampled := drawCuts cuts tape
      (sampled.1,parsed.2+constructed.2+sampled.2+1)

private theorem draw_value {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : (build n A w).1 = some cuts)
    (tape : Bits) :
    (draw source tape).1 = (DefaultFamilySampler.draw cuts (build_sound found).1.1 tape).map (fun answer => (frame answer).1) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,parsed,found]
  exact drawCuts_value _ _ _

theorem draw_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : (build n A w).1 = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget cuts.length ≤ tape.length) :
    ∃ X encoded consumed, (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget cuts.length ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  have sound := build_sound found
  obtain ⟨X,defaulted,consumed,reached,spent⟩ :=
    DefaultFamilySampler.draw_enough cuts sound.1.1 tape enough
  obtain ⟨actual,valid⟩ := sound.2.1 X (DefaultFamilySampler.draw_member cuts sound.1.1 reached)
  refine ⟨X,(frame ((X,defaulted),(tape.drop consumed,consumed))).1,consumed,?_,?_,spent,actual,valid⟩
  · rw [draw_value parsed found,reached,Option.map_some]
  · simp only [frame,mask_eq,MeasuredPairedOutputCodec.edge_spec]

private theorem selected_draw {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : (build n A w).1 = some cuts)
    (tape : Bits) :
    ComputedPotentialWire.selectedEdges n (draw source tape).1 =
      (DefaultFamilySampler.draw cuts (build_sound found).1.1 tape).map (fun out => out.1.1) := by
  rw [draw_value parsed found]
  cases selected : DefaultFamilySampler.draw cuts (build_sound found).1.1 tape with
  | none => rfl
  | some out =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := out
    simp only [ComputedPotentialWire.selectedEdges,Option.map_some,frame,mask_eq,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

theorem draw_fair_marginal {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : (build n A w).1 = some cuts)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget cuts.length)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 8*(weights w e : ℝ) := by
  have sound := build_sound found
  have fair := DefaultFamilySampler.fairTape_event cuts sound.1.1 (fun X => e ∈ X)
  simp only [selected_draw parsed found]
  rw [uniform_count cuts sound.1.1 e] at fair
  have marginal : ((cuts.countP fun X => decide (e ∈ X)) : ℝ)/cuts.length ≤ 4*(weights w e : ℝ) := by
    exact_mod_cast sound.2.2 e actual
  exact fair.trans ((mul_le_mul_of_nonneg_left marginal (by norm_num)).trans_eq (by ring))

private def frameBudget (n : ℕ) : ℕ :=
  MeasuredDirectDemandMask.tableBudget n 2+MeasuredPairedOutputCodec.budget n+2

private theorem frame_paid {n : ℕ} (answer : Result n) : (frame answer).2 ≤ frameBudget n := by
  have maskPaid : (mask answer.1.1).2 ≤ MeasuredDirectDemandMask.tableBudget n 2 :=
    MeasuredDirectDemandMask.table_paid _ (fun _ _ => le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add maskPaid (MeasuredPairedOutputCodec.edge_paid _)) 2

private theorem drawCuts_paid {n slots : ℕ} (cuts : List (Cut n)) (tape : Bits)
    (fits : cuts.length ≤ slots) :
    (drawCuts cuts tape).2 ≤ MeasuredLiteralDefaultSampler.sampleBudget slots+frameBudget n+1 := by
  by_cases positive : 0 < cuts.length
  · let selected := MeasuredDefaultFamilySampler.draw cuts positive tape
    have trials : FairBitWords.width cuts.length ≤ slots+1 :=
      Nat.add_le_add_right ((Nat.log2_le_self _).trans fits) 1
    have paid : selected.2 ≤ MeasuredLiteralDefaultSampler.sampleBudget slots :=
      (MeasuredDefaultFamilySampler.draw_paid cuts positive tape).trans (by
        unfold MeasuredLiteralDefaultSampler.sampleBudget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
        gcongr)
    cases picked : selected.1 with
    | none =>
      simp only [drawCuts,dite_eq_left positive,show MeasuredDefaultFamilySampler.draw cuts positive tape = selected from rfl,picked]
      omega
    | some answer =>
      have emitted := frame_paid answer
      simp only [drawCuts,dite_eq_left positive,show MeasuredDefaultFamilySampler.draw cuts positive tape = selected from rfl,picked]
      omega
  · simp only [drawCuts,dite_eq_right positive]
    omega

def budget (n width : ℕ) : ℕ :=
  MeasuredRescaleWire.unpackBudget n width+shapeCharge n+AddressedRationalCycleFamily.budget n width+
    MeasuredLiteralDefaultSampler.sampleBudget (2*(n+1))+frameBudget n+2

/-- The bound composes the parser and word ledgers with the existing host layout charges. -/
theorem draw_paid (source tape : Bits) :
    (draw source tape).2 ≤ budget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0) source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  cases result : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    have decoded := (MeasuredRescaleWire.unpackPaid_value source).symm.trans result
    simp only [result,Option.map_none,Option.getD_none] at parser
    simp only [draw,result,decoded,Option.map_none,Option.getD_none,budget]
    omega
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have decoded := (MeasuredRescaleWire.unpackPaid_value source).symm.trans result
    simp only [result,Option.map_some,Option.getD_some] at parser
    have constructed := build_paid A w (MeasuredRescaleWire.unpack_fields decoded).2
    cases reached : (build n A w).1 with
    | none =>
      simp only [draw,result,reached,decoded,Option.map_some,Option.getD_some,budget]
      omega
    | some cuts =>
      have chosen := drawCuts_paid cuts tape (build_sound reached).1.2
      simp only [draw,result,reached,decoded,Option.map_some,Option.getD_some,budget]
      omega

theorem draw_bad_frame {source tape : Bits} (bad : MeasuredRescaleWire.unpack source = none) :
    (draw source tape).1 = none := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,bad]

theorem draw_refused {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (refused : (build n A w).1 = none) :
    (draw source tape).1 = none := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,parsed,refused]

/-- The measured sampler and frame writer work for any nonempty cut family. -/
theorem drawCuts_enough {n : ℕ} (cuts : List (Finset (Fin n × Fin n))) (positive : 0 < cuts.length)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget cuts.length ≤ tape.length) :
    ∃ X encoded consumed, X ∈ cuts ∧ (drawCuts cuts tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget cuts.length := by
  obtain ⟨X,defaulted,consumed,reached,spent⟩ :=
    DefaultFamilySampler.draw_enough cuts positive tape enough
  refine ⟨X,(frame ((X,defaulted),(tape.drop consumed,consumed))).1,consumed,
    DefaultFamilySampler.draw_member cuts positive reached,?_,?_,spent⟩
  · rw [drawCuts_value cuts positive tape,reached,Option.map_some]
  · simp only [frame,mask_eq,MeasuredPairedOutputCodec.edge_spec]

theorem drawCuts_selected {n : ℕ} (cuts : List (Finset (Fin n × Fin n))) (positive : 0 < cuts.length)
    (tape : Bits) :
    ComputedPotentialWire.selectedEdges n (drawCuts cuts tape).1 =
      (DefaultFamilySampler.draw cuts positive tape).map (fun out => out.1.1) := by
  rw [drawCuts_value cuts positive tape]
  cases selected : DefaultFamilySampler.draw cuts positive tape with
  | none => rfl
  | some out =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := out
    simp only [ComputedPotentialWire.selectedEdges,Option.map_some,frame,mask_eq,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

theorem drawCuts_budget {n slots : ℕ} (cuts : List (Finset (Fin n × Fin n))) (tape : Bits)
    (fits : cuts.length ≤ slots) :
    (drawCuts cuts tape).2 ≤ MeasuredLiteralDefaultSampler.sampleBudget slots+
      (MeasuredDirectDemandMask.tableBudget n 2+MeasuredPairedOutputCodec.budget n+2)+1 :=
  drawCuts_paid cuts tape fits

end DirectedFlowCutGap.AddressedRationalCycleWire
