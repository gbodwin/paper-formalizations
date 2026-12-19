import DirectedFlowCutGap.CompactPrefixFrames

/-! The first successful prefix produces a valid integral cut at the same
simultaneous price. This event concerns the actual returned frame. -/
namespace DirectedFlowCutGap.CompactPrefixSuccess
open BinaryArithmetic (Bits value)
open CompactPrefixLoop (vertex edge)
open CompactPrefixFrames (encodeV encodeE)
open CompactFreshBits (Report)
open CompactPriceLaw (limit VertexBound EdgeBound)
open CompactFairWord (coin)
open FiniteAmplification (probability)
open scoped NNReal

private theorem lift {A : Type} {p : PMF Report} {q : PMF A}
    {encode : A → Bits} {bad : Option A → Prop} {good : Option Bits → Prop} {δ : ℝ}
    (law : p.map Report.frame = q.map (fun a => some (encode a)))
    (bound : probability (q.map some) bad ≤ δ)
    (imply : ∀ a ∈ q.support, ¬ bad (some a) → good (some (encode a))) :
    probability p (fun r => ¬ good r.frame) ≤ δ := by
  have push {X Y : Type} (d : PMF X) (f : X → Y) (P : Y → Prop) :
      probability (d.map f) P = probability d (fun x => P (f x)) := by
    unfold probability
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [← push p Report.frame (fun b => ¬ good b),law,push]
  rw [push] at bound
  refine le_trans ?_ bound
  unfold probability
  have finite (s : Set A) : q.toOuterMeasure s ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact q.tsum_coe_indicator_ne_top _
  apply ENNReal.toReal_mono (finite _) (PMF.toOuterMeasure_mono _ ?_)
  intro a h
  exact Classical.byContradiction fun ok => h.1 (imply a h.2 ok)

def GoodV {n : ℕ} (ε C : ℝ) (D : BinaryFractionalGuesses.Input n)
    (answer : Option Bits) : Prop :=
  let G := BinaryFractionalGuesses.decodeInput D
  ∃ frame mask, answer = some frame ∧
    MeasuredPairedOutputCodec.readVertex frame = some ⟨n,.cut mask,[]⟩ ∧
    IsIntegralCut G.graph (EncodedUnitCostReplication.selectedSet mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalCut G.graph w {d | d ∈ G.demands} →
      (cutCost (EncodedVertexSolver.capacity G) (EncodedUnitCostReplication.selectedSet mask) : ℝ) ≤
        limit n ε C (totalWeight w) (weightedCost (EncodedVertexSolver.capacity G) w)

def GoodE {n : ℕ} (ε C : ℝ) (D : EncodedEdgeInput.Input n)
    (answer : Option Bits) : Prop :=
  let G := EncodedEdgeInput.decodeInput D
  ∃ frame mask, answer = some frame ∧
    MeasuredPairedOutputCodec.readEdge frame = some ⟨n,.cut mask,[]⟩ ∧
    EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges G.graph ∧
    IsIntegralEdgeCut G.graph (EncodedEdgeRounding.selectedEdges mask) {d | d ∈ G.demands} ∧
    ∀ w, IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
      (edgeCutCost G.graph G.cost (EncodedEdgeRounding.selectedEdges mask) : ℝ) ≤
        limit n ε C (totalEdgeWeight G.graph w) (weightedEdgeCost G.graph G.cost w)



theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C D r.frame) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C D r.frame) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by
  obtain ⟨C,h,v,e⟩ := CompactPriceLaw.simultaneous ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    have bound := v n (value k) D s parsed
    dsimp only at bound
    rw [CompactPriceLaw.vertex_eq,AddressedPairedVertex.fairTape _ D s parsed] at bound
    apply lift (encode:=fun a => encodeV a []) (CompactPrefixFrames.vertex_law s k D parsed) bound
    intro a mem ok
    have valid := PhysicalPairedVertex.support_valid (value k) D mem
    cases a with
    | invalid => exact False.elim valid
    | infeasible pair => exact False.elim (valid feasible)
    | cut mask =>
      refine ⟨_,mask,rfl,MeasuredPairedOutputCodec.vertex_spec _,valid,?_⟩
      intro w hw
      exact le_of_not_gt fun high => ok ⟨w,hw,high⟩
  · intro n k D s parsed feasible
    have bound := e n (value k) D s parsed
    dsimp only at bound
    rw [CompactPriceLaw.edge_eq,AddressedPairedEdge.fairTape _ D s parsed] at bound
    apply lift (encode:=fun a => encodeE a []) (CompactPrefixFrames.edge_law s k D parsed) bound
    intro a mem ok
    have valid := PhysicalPairedEdge.support_valid (value k) (EncodedEdgeInput.decodeInput D) mem
    cases a with
    | invalid => exact False.elim valid
    | infeasible pair => exact False.elim (valid feasible)
    | cut mask =>
      refine ⟨_,mask,rfl,MeasuredPairedOutputCodec.edge_spec _,valid.1,valid.2,?_⟩
      intro w hw
      exact le_of_not_gt fun high => ok ⟨w,hw,high⟩

end DirectedFlowCutGap.CompactPrefixSuccess
