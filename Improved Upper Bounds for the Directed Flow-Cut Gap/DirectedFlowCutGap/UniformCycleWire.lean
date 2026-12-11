import DirectedFlowCutGap.UniformCycleEdgeFactor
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

private def drawCore {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option (Result n) :=
  (UniformCycleEdgeFactor.build n A w).bind fun cuts =>
    if h : 0 < n then DefaultFamilySampler.draw (List.ofFn cuts) (by simpa using h) tape else none

private def frame {n : ℕ} (answer : Result n) : Bits :=
  (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask answer.1.1),answer.2.1⟩).1

def draw (source tape : Bits) : Option Bits :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨_,A,w⟩ => (drawCore A w tape).map frame

private theorem positive_of_build {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformCycleEdgeFactor.build n A w = some cuts) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

theorem draw_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleEdgeFactor.build n A w = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget n ≤ tape.length) :
    ∃ X encoded consumed, draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget n ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  have positive := positive_of_build found
  have nonempty : 0 < (List.ofFn cuts).length := by simpa using positive
  obtain ⟨X,defaulted,used,picked,usedBound⟩ := DefaultFamilySampler.draw_enough
    (List.ofFn cuts) nonempty tape (by simpa using enough)
  have member := DefaultFamilySampler.draw_member (List.ofFn cuts) nonempty picked
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  obtain ⟨actual,valid⟩ := (UniformCycleEdgeFactor.build_sound A w found).1 i
  refine ⟨cuts i,frame ((cuts i,defaulted),(tape.drop used,used)),used,?_,?_,?_,actual,valid⟩
  · simp only [draw,parsed,Option.bind_some,drawCore,found,dite_eq_left positive,picked,Option.map_some]
  · exact MeasuredPairedOutputCodec.edge_spec _
  · simpa using usedBound

private theorem selected_draw {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    ComputedPotentialWire.selectedEdges n (draw source tape) = (drawCore A w tape).map (fun out => out.1.1) := by
  unfold draw
  rw [parsed,Option.bind_some]
  change ComputedPotentialWire.selectedEdges n ((drawCore A w tape).map frame) = _
  cases returned : drawCore A w tape with
  | none => rfl
  | some reached =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := reached
    simp only [ComputedPotentialWire.selectedEdges,Option.map_some,frame,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

theorem ideal_marginal {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : UniformCycleEdgeFactor.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability (FiniteDrawTrees.uniformDraw n (positive_of_build found)) (fun i => e ∈ cuts i) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  have each (i : Fin n) : (if e ∈ cuts i then (n : ℝ)⁻¹ else 0) =
      (if e ∈ cuts i then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by split <;> simp
  unfold FiniteDrawTrees.uniformDraw
  rw [probability_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [each]
  rw [← Finset.sum_mul,Finset.sum_boole,← div_eq_mul_inv]
  exact_mod_cast (UniformCycleEdgeFactor.build_sound A w found).2 e actual

private theorem uniform_cast {m n : ℕ} (eq : m = n) (pos₁ : 0 < m) (pos₂ : 0 < n) (P : Fin n → Prop) :
    probability (FiniteDrawTrees.uniformDraw m pos₁) (fun i => P (i.cast eq)) =
      probability (FiniteDrawTrees.uniformDraw n pos₂) P := by
  subst n
  rfl

theorem draw_fair_factor {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : UniformCycleEdgeFactor.build n A w = some cuts) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget n)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2 * ((ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e) := by
  have positive := positive_of_build found
  have nonempty : 0 < (List.ofFn cuts).length := by simpa using positive
  have event := DefaultFamilySampler.fairTape_event (List.ofFn cuts) nonempty (fun X => e ∈ X)
  have domain : (List.ofFn cuts).length = n := List.length_ofFn
  have samplers : ∀ tape, drawCore A w tape = DefaultFamilySampler.draw (List.ofFn cuts) nonempty tape := by
    intro tape
    simp only [drawCore,found,Option.bind_some,dite_eq_left positive]
  simp only [selected_draw parsed,samplers]
  have same : ∀ i : Fin (List.ofFn cuts).length, (List.ofFn cuts).get i = cuts (i.cast domain) := by
    intro i
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  rw [congrArg DefaultFamilySampler.tapeBudget domain] at event
  simp only [same] at event
  rw [uniform_cast domain nonempty positive (fun i => e ∈ cuts i)] at event
  exact event.trans (mul_le_mul_of_nonneg_left (ideal_marginal found e actual) (by norm_num))

end DirectedFlowCutGap.UniformCycleWire
