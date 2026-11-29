import OnlineReachabilityPreservers.GraphRelabel
import OnlineReachabilityPreservers.SteinerWeightedNetwork

/-! Changing the vertex labels preserves the exact weighted separator and trace. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V W A : Type*}

/-- Transport a value attached to an ordered pair along a vertex equivalence. -/
def relabelArcValues (labels : V ≃ W) (values : V × V → A) : W × W → A :=
  values ∘ (labels.prodCongr labels).symm

@[simp]
theorem relabelArcValues_apply (labels : V ≃ W) (values : V × V → A) (u v : V) :
    relabelArcValues labels values (labels u,labels v) = values (u,v) := by
  change values ((labels.prodCongr labels).symm ((labels.prodCongr labels) (u,v))) = values (u,v)
  rw [Equiv.symm_apply_apply]

private theorem relabelProdEmbedding (labels : V ≃ W) :
    (labels.prodCongr labels).toEmbedding = labels.toEmbedding.prodMap labels.toEmbedding := by
  ext e <;> rfl

variable [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

private theorem ValidArcFlow.relabel {c flow : ArcFlow V} {s t : V} {sent : ℕ}
    (valid : ValidArcFlow c s t sent flow) (labels : V ≃ W) :
    ValidArcFlow (relabelArcValues labels c) (labels s) (labels t) sent (relabelArcValues labels flow) := by
  constructor
  · intro source target
    obtain ⟨u,rfl⟩ := labels.surjective source
    obtain ⟨v,rfl⟩ := labels.surjective target
    simpa only [relabelArcValues_apply] using valid.skew u v
  · intro arc
    exact valid.upper ((labels.prodCongr labels).symm arc)
  · intro vertex
    obtain ⟨u,rfl⟩ := labels.surjective vertex
    have total : divergence (relabelArcValues labels flow) (labels u) = divergence flow u := by
      unfold divergence
      exact (Fintype.sum_equiv labels _ _ (fun v => (relabelArcValues_apply labels flow u v).symm)).symm
    rw [total,valid.balance]
    simp only [Equiv.apply_eq_iff_eq]

omit [LinearOrder V] [LinearOrder W] in
private theorem residualArcs_relabel (labels : V ≃ W) (c flow : ArcFlow V) :
    residualArcs (relabelArcValues labels c) (relabelArcValues labels flow) =
      (residualArcs c flow).map (labels.prodCongr labels).toEmbedding := by
  ext arc
  simp [residualArcs,relabelArcValues]

private theorem residualReach_relabel (labels : V ≃ W) (c flow : ArcFlow V) (s : V) :
    residualReach (relabelArcValues labels c) (relabelArcValues labels flow) (labels s) =
      (residualReach c flow s).map labels.toEmbedding := by
  ext vertex
  obtain ⟨v,rfl⟩ := labels.surjective vertex
  simp only [mem_map_equiv,Equiv.symm_apply_apply,mem_residualReach,residualArcs_relabel,relabelProdEmbedding]
  exact reach_relabel labels.toEmbedding

/-- The canonical low-capacity cut transports along any bijection of the vertex types. -/
theorem findLowCapacityCut_relabel (labels : V ≃ W) (c : ArcFlow V) (s t : V) (supply : ℕ)
    (nonnegative : ∀ e, 0 ≤ c e) :
    findLowCapacityCut (relabelArcValues labels c) (labels s) (labels t) supply =
      (findLowCapacityCut c s t supply).map (fun cut => cut.map labels.toEmbedding) := by
  let run := unitAugmentations c s t supply (fun _ => 0)
  obtain ⟨valid,within,stuck⟩ := unitAugmentations_zero_spec c s t supply nonnegative
  change ValidArcFlow c s t run.2 run.1 at valid
  have stall (small : run.2 < supply) :
      ¬ Reach (residualArcs (relabelArcValues labels c) (relabelArcValues labels run.1)) (labels s) (labels t) := by
    rw [residualArcs_relabel,relabelProdEmbedding]
    intro path
    exact stuck small ((reach_relabel (G := residualArcs c run.1) labels.toEmbedding (a := s) (b := t)).mp path)
  have nonneg : ∀ e, 0 ≤ relabelArcValues labels c e := fun e => nonnegative ((labels.prodCongr labels).symm e)
  rw [findLowCapacityCut_eq_terminal nonneg (valid.relabel labels) within stall]
  change (if run.2 = supply then none else some
      (residualReach (relabelArcValues labels c) (relabelArcValues labels run.1) (labels s))) =
    (if run.2 = supply then none else some (residualReach c run.1 s)).map _
  split <;> simp only [Option.map_none,Option.map_some,residualReach_relabel]

/-- Relabel both terminals and the free network for one request. -/
def WeightedNetworkDemand.relabel (labels : V ≃ W) (request : WeightedNetworkDemand V) : WeightedNetworkDemand W :=
  ⟨request.free.map (labels.prodCongr labels).toEmbedding,labels request.source,labels request.sink⟩

omit [Fintype V] [Fintype W] in
private theorem outgoingCut_relabel (labels : V ≃ W) (arcs : Arcs V) (cut : Finset V) :
    outgoingCut (arcs.map (labels.prodCongr labels).toEmbedding) (cut.map labels.toEmbedding) =
      (outgoingCut arcs cut).map (labels.prodCongr labels).toEmbedding := by
  ext e
  obtain ⟨⟨u,v⟩,rfl⟩ := (labels.prodCongr labels).surjective e
  simp [outgoingCut,Equiv.prodCongr_apply]

omit [Fintype V] [Fintype W] in
private theorem weightedNetworkCapacity_relabel (labels : V ≃ W) (arcs : Arcs V) (d : WeightedNetworkDemand V)
    (weight initial : V × V → ℕ) (scale : ℕ) :
    weightedNetworkCapacity (arcs.map (labels.prodCongr labels).toEmbedding) (d.relabel labels)
      (relabelArcValues labels weight) (relabelArcValues labels initial) scale =
      relabelArcValues labels (weightedNetworkCapacity arcs d weight initial scale) := by
  funext e
  obtain ⟨⟨u,v⟩,rfl⟩ := (labels.prodCongr labels).surjective e
  change weightedNetworkCapacity _ _ _ _ _ (labels u,labels v) = _
  have asPair : (labels u,labels v) = (labels.prodCongr labels) (u,v) := rfl
  simp only [weightedNetworkCapacity,WeightedNetworkDemand.relabel,mem_map_equiv,asPair,Equiv.symm_apply_apply,
    relabelArcValues,Function.comp_apply]

/-- A relabeled request produces the same weighted separator cut with its endpoints relabeled. -/
theorem weightedNetworkViolation_relabel (labels : V ≃ W) (arcs : Arcs V) (d : WeightedNetworkDemand V)
    (weight initial : V × V → ℕ) (scale : ℕ) :
    weightedNetworkViolation (arcs.map (labels.prodCongr labels).toEmbedding) (d.relabel labels)
      (relabelArcValues labels weight) scale (relabelArcValues labels initial) =
      (weightedNetworkViolation arcs d weight scale initial).map (fun cut => cut.map (labels.prodCongr labels).toEmbedding) := by
  unfold weightedNetworkViolation
  rw [weightedNetworkCapacity_relabel]
  change (findLowCapacityCut (relabelArcValues labels (weightedNetworkCapacity arcs d weight initial scale))
      (labels d.source) (labels d.sink) scale).map _ = _
  rw [findLowCapacityCut_relabel labels _ _ _ _ (weightedNetworkCapacity_nonneg arcs d weight initial scale),
    Option.map_map,Option.map_map]
  congr 1
  funext cut
  exact outgoingCut_relabel labels arcs cut

omit [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W] in
private theorem relabelWeightedTotal (labels : V ≃ W) (arcs : Arcs V) (weight : V × V → ℕ) :
    (∑ e ∈ arcs.map (labels.prodCongr labels).toEmbedding, relabelArcValues labels weight e) = ∑ e ∈ arcs, weight e := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg weight ((labels.prodCongr labels).symm_apply_apply e)

omit [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W] in
/-- Relabeling preserves the exact unary supply. -/
theorem weightedCoverScale_relabel (labels : V ≃ W) (arcs : Arcs V) (weight : V × V → ℕ) :
    weightedCoverScale (arcs.map (labels.prodCongr labels).toEmbedding) (relabelArcValues labels weight) =
      weightedCoverScale arcs weight := by
  simp only [weightedCoverScale,relabelWeightedTotal]

omit [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W] in
/-- Relabeling preserves the exact round allowance. -/
theorem weightedCoverFuel_relabel (labels : V ≃ W) (arcs : Arcs V) (weight : V × V → ℕ) :
    weightedCoverFuel (arcs.map (labels.prodCongr labels).toEmbedding) (relabelArcValues labels weight) =
      weightedCoverFuel arcs weight := by
  simp only [weightedCoverFuel,weightedCoverScale_relabel,relabelWeightedTotal]

omit [Fintype V] [Fintype W] in
private theorem chargeWeightedCut_relabel (labels : V ≃ W) (cut : Arcs V) (initial : V × V → ℕ) :
    chargeWeightedCut (cut.map (labels.prodCongr labels).toEmbedding) (relabelArcValues labels initial) =
      relabelArcValues labels (chargeWeightedCut cut initial) := by
  funext e
  simp only [chargeWeightedCut,mem_map_equiv,relabelArcValues,Function.comp_apply]

private theorem weightedCoverLoop_relabel (labels : V ≃ W) (arcs : Arcs V) (d : WeightedNetworkDemand V)
    (weight : V × V → ℕ) (scale fuel : ℕ) (initial : V × V → ℕ) :
    let out := weightedCoverLoop (weightedNetworkViolation arcs d weight scale) fuel initial
    weightedCoverLoop (weightedNetworkViolation (arcs.map (labels.prodCongr labels).toEmbedding) (d.relabel labels)
      (relabelArcValues labels weight) scale) fuel (relabelArcValues labels initial) =
      (relabelArcValues labels out.1,out.2.map (fun cut => cut.map (labels.prodCongr labels).toEmbedding)) := by
  induction fuel generalizing initial with
  | zero => rfl
  | succ fuel ih =>
    simp only [weightedCoverLoop,weightedNetworkViolation_relabel]
    cases h : weightedNetworkViolation arcs d weight scale initial with
    | none => rfl
    | some cut =>
      simp only [Option.map_some,chargeWeightedCut_relabel,ih,List.map_cons]

/-- Relabeling the weighted network preserves each sequential demand update. -/
theorem weightedNetworkStep_relabel (labels : V ≃ W) (arcs : Arcs V) (d : WeightedNetworkDemand V)
    (weight initial : V × V → ℕ) :
    let out := weightedNetworkStep arcs weight d initial
    weightedNetworkStep (arcs.map (labels.prodCongr labels).toEmbedding) (relabelArcValues labels weight)
      (d.relabel labels) (relabelArcValues labels initial) =
      (relabelArcValues labels out.1,out.2.map (fun cut => cut.map (labels.prodCongr labels).toEmbedding)) := by
  simp only [weightedNetworkStep,weightedCoverScale_relabel,weightedCoverFuel_relabel,weightedCoverLoop_relabel]

/-- Changing the vertex labels preserves the exact chronological cut trace and final charges. -/
theorem weightedNetworkRun_relabel (labels : V ≃ W) (arcs : Arcs V) (requests : List (WeightedNetworkDemand V))
    (weight initial : V × V → ℕ) :
    let out := weightedNetworkRun arcs weight requests initial
    weightedNetworkRun (arcs.map (labels.prodCongr labels).toEmbedding) (relabelArcValues labels weight)
      (requests.map (WeightedNetworkDemand.relabel labels)) (relabelArcValues labels initial) =
      (relabelArcValues labels out.1,out.2.map (fun cut => cut.map (labels.prodCongr labels).toEmbedding)) := by
  induction requests generalizing initial with
  | nil => rfl
  | cons request rest ih =>
    simp only [List.map_cons,weightedNetworkRun,weightedNetworkStep_relabel,ih,List.map_append]

end OnlineReachabilityPreservers
