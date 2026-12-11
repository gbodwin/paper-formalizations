import DirectedFlowCutGap.UniformCycleOrbitFactor
import DirectedFlowCutGap.UniformRationalCycleOrbit
import DirectedFlowCutGap.ComputedPotentialWire

/-! A checked ordered cycle has a short cut family. This entry samples from
the family and returns the standard cut frame and the unread tape. -/
namespace DirectedFlowCutGap.UniformCycleWire

open scoped BigOperators NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open FiniteAmplification (probability probability_eq_sum)

private abbrev Cut (n : ℕ) := Finset (Fin n × Fin n)
private abbrev Result (n : ℕ) := (Cut n × Bool) × EncodedSolverBits.Tape

private abbrev Builder := (n : ℕ) → Adjacency n → Weights n → Option (Fin n → Cut n)

private def drawCore {n : ℕ} (family : Option (Fin n → Cut n)) (tape : Bits) : Option (Result n) :=
  family.bind fun cuts =>
    if h : 0 < n then DefaultFamilySampler.draw (List.ofFn cuts) (by simpa using h) tape else none

private def frame {n : ℕ} (answer : Result n) : Bits :=
  (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask answer.1.1),answer.2.1⟩).1

private def drawFrom (build : Builder) (source tape : Bits) : Option Bits :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ => (drawCore (build n A w) tape).map frame

def draw (source tape : Bits) : Option Bits := drawFrom UniformCycleEdgeFactor.build source tape

/-- Draw a valid cut from a certified cycle in its original labeling. -/
def drawOrbit (source tape : Bits) : Option Bits := drawFrom UniformCycleOrbitFactor.build source tape

private theorem positive_of_build {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformCycleEdgeFactor.build n A w = some cuts) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

private theorem positive_of_orbit_build {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformCycleOrbitFactor.build n A w = some cuts) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

private theorem drawFrom_enough {build : Builder} {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n} (positive : 0 < n)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : build n A w = some cuts)
    (certified : ∀ i, cuts i ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) (cuts i) (edgeThresholdDemands (graph A) (weights w)))
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget n ≤ tape.length) :
    ∃ X encoded consumed, drawFrom build source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget n ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  have nonempty : 0 < (List.ofFn cuts).length := by simpa using positive
  obtain ⟨X,defaulted,used,picked,usedBound⟩ := DefaultFamilySampler.draw_enough
    (List.ofFn cuts) nonempty tape (by simpa using enough)
  have member := DefaultFamilySampler.draw_member (List.ofFn cuts) nonempty picked
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  obtain ⟨actual,valid⟩ := certified i
  refine ⟨cuts i,frame ((cuts i,defaulted),(tape.drop used,used)),used,?_,?_,?_,actual,valid⟩
  · simp only [drawFrom,parsed,Option.bind_some,drawCore,found,dite_eq_left positive,picked,Option.map_some]
  · exact MeasuredPairedOutputCodec.edge_spec _
  · simpa using usedBound

theorem draw_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleEdgeFactor.build n A w = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget n ≤ tape.length) :
    ∃ X encoded consumed, draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget n ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) :=
  drawFrom_enough (positive_of_build found) parsed found (UniformCycleEdgeFactor.build_sound A w found).1 tape enough

theorem drawOrbit_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleOrbitFactor.build n A w = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget n ≤ tape.length) :
    ∃ X encoded consumed, drawOrbit source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget n ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) :=
  drawFrom_enough (positive_of_orbit_build found) parsed found (UniformCycleOrbitFactor.build_sound A w found).1 tape enough

private theorem selected_drawFrom {build : Builder} {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    ComputedPotentialWire.selectedEdges n (drawFrom build source tape) = (drawCore (build n A w) tape).map (fun out => out.1.1) := by
  unfold drawFrom
  rw [parsed,Option.bind_some]
  change ComputedPotentialWire.selectedEdges n ((drawCore (build n A w) tape).map frame) = _
  cases returned : drawCore (build n A w) tape with
  | none => rfl
  | some reached =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := reached
    simp only [ComputedPotentialWire.selectedEdges,Option.map_some,frame,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

private theorem uniform_marginal {n : ℕ} (positive : 0 < n) (cuts : Fin n → Cut n) (e : Fin n × Fin n) :
    probability (FiniteDrawTrees.uniformDraw n positive) (fun i => e ∈ cuts i) =
      (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ) / n := by
  have each (i : Fin n) : (if e ∈ cuts i then (n : ℝ)⁻¹ else 0) =
      (if e ∈ cuts i then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by split <;> simp
  unfold FiniteDrawTrees.uniformDraw
  rw [probability_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [each]
  rw [← Finset.sum_mul,Finset.sum_boole,← div_eq_mul_inv]

theorem ideal_marginal {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformCycleEdgeFactor.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability (FiniteDrawTrees.uniformDraw n (positive_of_build found)) (fun i => e ∈ cuts i) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  rw [uniform_marginal]
  exact_mod_cast (UniformCycleEdgeFactor.build_sound A w found).2 e actual

private theorem uniform_cast {m n : ℕ} (eq : m = n) (pos₁ : 0 < m) (pos₂ : 0 < n) (P : Fin n → Prop) :
    probability (FiniteDrawTrees.uniformDraw m pos₁) (fun i => P (i.cast eq)) =
      probability (FiniteDrawTrees.uniformDraw n pos₂) P := by
  subst n
  rfl

private theorem drawFrom_fair_factor {build : Builder} {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n} (positive : 0 < n)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : build n A w = some cuts) (e : Fin n × Fin n) {limit : ℝ}
    (bound : probability (FiniteDrawTrees.uniformDraw n positive) (fun i => e ∈ cuts i) ≤ limit) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget n)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (drawFrom build source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2 * limit := by
  have nonempty : 0 < (List.ofFn cuts).length := by simpa using positive
  have event := DefaultFamilySampler.fairTape_event (List.ofFn cuts) nonempty (fun X => e ∈ X)
  have domain : (List.ofFn cuts).length = n := List.length_ofFn
  have samplers : ∀ tape, drawCore (build n A w) tape = DefaultFamilySampler.draw (List.ofFn cuts) nonempty tape := by
    intro tape
    simp only [drawCore,found,Option.bind_some,dite_eq_left positive]
  simp only [selected_drawFrom parsed,samplers]
  have same : ∀ i : Fin (List.ofFn cuts).length, (List.ofFn cuts).get i = cuts (i.cast domain) := by
    intro i
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  rw [congrArg DefaultFamilySampler.tapeBudget domain] at event
  simp only [same] at event
  rw [uniform_cast domain nonempty positive (fun i => e ∈ cuts i)] at event
  exact event.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

theorem draw_fair_factor {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleEdgeFactor.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget n)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2 * ((ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e) :=
  drawFrom_fair_factor (positive_of_build found) parsed found e (ideal_marginal found e actual)

theorem drawOrbit_fair_factor {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleOrbitFactor.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget n)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (drawOrbit source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2 * ((ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e) := by
  apply drawFrom_fair_factor (positive_of_orbit_build found) parsed found e
  rw [uniform_marginal]
  exact_mod_cast (UniformCycleOrbitFactor.build_sound A w found).2 e actual

/-- Draw from the checked cyclic rotations at any positive uniform rational weight. -/
def drawRationalOrbit (source tape : Bits) : Option Bits :=
  drawFrom UniformRationalCycleOrbit.build source tape

theorem drawRationalOrbit_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformRationalCycleOrbit.build n A w = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget n ≤ tape.length) :
    ∃ X encoded consumed, drawRationalOrbit source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget n ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) :=
  drawFrom_enough (UniformRationalCycleOrbit.build_positive found) parsed found
    (UniformRationalCycleOrbit.build_sound A w found).1 tape enough

theorem idealRationalOrbit_marginal {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformRationalCycleOrbit.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability (FiniteDrawTrees.uniformDraw n (UniformRationalCycleOrbit.build_positive found)) (fun i => e ∈ cuts i) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  rw [uniform_marginal]
  exact_mod_cast (UniformRationalCycleOrbit.build_sound A w found).2 e actual

theorem drawRationalOrbit_fair_factor {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n}
    {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformRationalCycleOrbit.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget n)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (drawRationalOrbit source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2 * ((ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e) :=
  drawFrom_fair_factor (UniformRationalCycleOrbit.build_positive found) parsed found e
    (idealRationalOrbit_marginal found e actual)

end DirectedFlowCutGap.UniformCycleWire
