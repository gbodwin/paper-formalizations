import DirectedFlowCutGap.RationalWeightedCycleFamily
import DirectedFlowCutGap.ComputedPotentialWire
import DirectedFlowCutGap.ShortUniformResidualBlocks

/-! A checked literal ordered cycle uses the short unequal-weight family
and the standard bounded fair-tape sampler. -/
namespace DirectedFlowCutGap.RationalWeightedCycleWire

open scoped NNReal NNRat ENNReal BigOperators
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open UniformCycleEdgeFactor (cycle arc)
open RationalEdgeThresholds (Weights weights cost)
open FiniteAmplification (probability probability_eq_sum)

private abbrev Cut (n : ℕ) := Finset (Fin n × Fin n)
private abbrev Result (n : ℕ) := (Cut n × Bool) × EncodedSolverBits.Tape

private def ordered {n : ℕ} [NeZero n] (A : Adjacency n) : Bool :=
  (List.finRange n).all fun s => (List.finRange n).all fun t =>
    decide (A[s.val][t.val] = true ↔ t = s+1)

private theorem ordered_graph {n : ℕ} [NeZero n] {A : Adjacency n} (found : ordered A = true) :
    graph A = cycle n := by
  simp only [ordered,List.all_eq_true,decide_eq_true_eq] at found
  ext s t
  exact found s (List.mem_finRange _) t (List.mem_finRange _)

private def arcWeights {n : ℕ} [NeZero n] (w : Weights n) (i : Fin n) : ℚ≥0 :=
  (BinaryRational.decode w[i.val][(i+1).val]).value

private theorem arc_weights {n : ℕ} [NeZero n] (w : Weights n) (s t : Fin n)
    (adjacent : (cycle n).Adj s t) :
    RationalWeightedCycleFamily.originalWeight (arcWeights w) (s,t) = weights w (s,t) := by
  change t = s+1 at adjacent
  subst t
  rfl

def build : (n : ℕ) → Adjacency n → Weights n → Option (List (Cut n))
  | 0, _, _ => none
  | _n+1, A, w => if ordered A then some (RationalWeightedCycleFamily.family (arcWeights w)) else none

theorem build_sound {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (found : build n A w = some cuts) :
    (0 < cuts.length ∧ cuts.length ≤ 2*(n+1)) ∧
    (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
    (∀ e ∈ graphEdges (graph A), ((cuts.countP fun X => decide (e ∈ X)) : ℝ≥0)/cuts.length ≤ 4*weights w e) := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [build] at found
    split at found
    · rename_i accepted
      cases found
      have shape := ordered_graph accepted
      have demandSet : edgeThresholdDemands (cycle (n+1)) (RationalWeightedCycleFamily.originalWeight (arcWeights w)) =
          edgeThresholdDemands (cycle (n+1)) (weights w) := by
        ext ⟨s,t⟩
        change (1 ≤ edgeDistance _ _ s t) ↔ (1 ≤ edgeDistance _ _ s t)
        rw [edgeDistance_congr_on_edges _ s t (arc_weights w)]
      rw [shape]
      refine ⟨RationalWeightedCycleFamily.family_horizon _,?_,?_⟩
      · rw [← demandSet]
        exact fun _ mem => RationalWeightedCycleFamily.family_valid _ mem
      · rintro ⟨s,t⟩ relevant
        have step : t = s+1 := (mem_graphEdges _ _).mp relevant
        subst t
        exact RationalWeightedCycleFamily.family_marginal (arcWeights w) s
    · contradiction

private def drawCore {n : ℕ} (cuts : List (Cut n)) (tape : Bits) : Option (Result n) :=
  if h : 0 < cuts.length then DefaultFamilySampler.draw cuts h tape else none

private def frame {n : ℕ} (answer : Result n) : Bits :=
  (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask answer.1.1),answer.2.1⟩).1

def draw (source tape : Bits) : Option Bits :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    (build n A w).bind fun cuts => (drawCore cuts tape).map frame

theorem draw_enough {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : build n A w = some cuts)
    (tape : Bits) (enough : DefaultFamilySampler.tapeBudget cuts.length ≤ tape.length) :
    ∃ X encoded consumed, draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded = some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ DefaultFamilySampler.tapeBudget cuts.length ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  have sound := build_sound found
  have positive := sound.1.1
  obtain ⟨X,defaulted,consumed,reached,spent⟩ := DefaultFamilySampler.draw_enough cuts positive tape enough
  have member := DefaultFamilySampler.draw_member cuts positive reached
  obtain ⟨actual,valid⟩ := sound.2.1 X member
  refine ⟨X,frame ((X,defaulted),(tape.drop consumed,consumed)),consumed,?_,?_,spent,actual,valid⟩
  · simp only [draw,parsed,found,Option.bind_some,drawCore,dite_eq_left positive,reached,Option.map_some]
  · exact MeasuredPairedOutputCodec.edge_spec _

private theorem selected_draw {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : build n A w = some cuts) (tape : Bits) :
    ComputedPotentialWire.selectedEdges n (draw source tape) = (drawCore cuts tape).map (fun out => out.1.1) := by
  simp only [draw,parsed,found,Option.bind_some]
  cases selected : drawCore cuts tape with
  | none => rfl
  | some out =>
    obtain ⟨⟨X,defaulted⟩,suffix,used⟩ := out
    simp only [ComputedPotentialWire.selectedEdges,Option.map_some,frame,Option.bind_some,
      MeasuredPairedOutputCodec.edge_spec,MeasuredPairedCutSearch.unpack_tag,DirectDemandWire.mask_edges]

private theorem uniform_count {n : ℕ} (cuts : List (Cut n)) (positive : 0 < cuts.length) (e : Fin n × Fin n) :
    probability (FiniteDrawTrees.uniformDraw cuts.length positive) (fun i => e ∈ cuts.get i) =
      ((cuts.countP (fun X => decide (e ∈ X)) : ℕ) : ℝ)/cuts.length := by
  unfold FiniteDrawTrees.uniformDraw
  rw [probability_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have splitWeight (i : Fin cuts.length) :
      (if e ∈ cuts.get i then (cuts.length : ℝ)⁻¹ else 0) =
      (if e ∈ cuts.get i then (1 : ℝ) else 0)*(cuts.length : ℝ)⁻¹ := by split <;> simp
  simp_rw [splitWeight]
  rw [← Finset.sum_mul,Finset.sum_boole,← div_eq_mul_inv]
  congr 2
  have count := ShortUniformResidualBlocks.countP_ofFn_eq_card
    (fun i : Fin cuts.length => cuts.get i) (fun X => e ∈ X)
  simpa only [List.ofFn_get] using count.symm

theorem draw_fair_marginal {n : ℕ} {source : Bits} {A : Adjacency n} {w : Weights n} {cuts : List (Cut n)}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (found : build n A w = some cuts)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget cuts.length)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape))) (fun out => out.elim False (fun X => e ∈ X)) ≤
      8*(weights w e : ℝ) := by
  have sound := build_sound found
  have positive := sound.1.1
  have fair := DefaultFamilySampler.fairTape_event cuts positive (fun X => e ∈ X)
  simp only [selected_draw parsed found,drawCore,dite_eq_left positive]
  rw [uniform_count cuts positive e] at fair
  have marginal : ((cuts.countP fun X => decide (e ∈ X)) : ℝ)/cuts.length ≤ 4*(weights w e : ℝ) := by
    exact_mod_cast sound.2.2 e actual
  exact fair.trans ((mul_le_mul_of_nonneg_left marginal (by norm_num)).trans_eq (by ring))

end DirectedFlowCutGap.RationalWeightedCycleWire
