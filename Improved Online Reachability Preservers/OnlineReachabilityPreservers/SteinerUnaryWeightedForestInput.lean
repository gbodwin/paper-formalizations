import OnlineReachabilityPreservers.SteinerUnaryWeightedNativeTraceMachine
import OnlineReachabilityPreservers.SteinerUnaryArcCountMachine
import OnlineReachabilityPreservers.SteinerWeightedNetworkRelabel

/-! The indexed weighted input for the original unit-cost graph's metric forest. -/

namespace OnlineReachabilityPreservers

open Finset Turing

/-- Finite labels for the forest layer and both terminal layers. -/
abbrev SteinerIndexedForestVertex (n h : ℕ) := Fin (steinerForestNetworkSize n h)

private def forestOrderedArcRows {m : ℕ} (edges : Arcs (Fin m)) : List (Fin m × Fin m) :=
  (steinerAllArcQueries m).filter (fun e => decide (e ∈ edges))

private theorem forestOrderedArcRows_exact {m : ℕ} (edges : Arcs (Fin m)) :
    (forestOrderedArcRows edges).toFinset = edges := by
  ext arc
  simp only [forestOrderedArcRows,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right (steinerAllArcQueries_cover arc)

private theorem forestOrderedArcRows_nodup {m : ℕ} (edges : Arcs (Fin m)) :
    (forestOrderedArcRows edges).Nodup :=
  (steinerAllArcQueries_nodup m).filter _

private theorem forestOrderedArcRows_length_le {m : ℕ} (edges : Arcs (Fin m)) :
    (forestOrderedArcRows edges).length ≤ m*m :=
  (List.length_filter_le _ _).trans_eq (steinerAllArcQueries_length m)

/-- Prepared weighted fields in the indexed metric forest. -/
structure SteinerUnaryWeightedForestInput (n h : ℕ) where
  prices : List ((SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h) × Option ℕ)
  paid : List (SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h)
  requests : List (WeightedNetworkRequestRows (SteinerIndexedForestVertex n h))

/-- List each demand's free arcs in the same pair order as the paid table. -/
def steinerUnaryForestWeightedRequest {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (d : Fin n × Fin n) :
    WeightedNetworkRequestRows (SteinerIndexedForestVertex n h) :=
  let request := (forestNetworkDemand G h d).relabel (steinerForestNetworkIndex n h)
  ⟨forestOrderedArcRows request.free,request.source,request.sink⟩

/-- The prepared free arcs and terminals are the genuine forest demand under the index equivalence. -/
theorem steinerUnaryForestWeightedRequest_ref {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (d : Fin n × Fin n) :
    (steinerUnaryForestWeightedRequest G h d).reference =
      (forestNetworkDemand G h d).relabel (steinerForestNetworkIndex n h) := by
  unfold steinerUnaryForestWeightedRequest WeightedNetworkRequestRows.reference
  simp only [forestOrderedArcRows_exact]

/-- Use every indexed pair once, with exactly the paid metric links carrying positive unary prices. -/
def steinerUnaryWeightedForestInput {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    SteinerUnaryWeightedForestInput n h :=
  let labels := steinerForestNetworkIndex n h
  let originalPaid := forestNetworkPriced G (heightForest G h)
  let paid := forestOrderedArcRows (originalPaid.map (labels.prodCongr labels).toEmbedding)
  let prices := steinerWeightedPricePackets paid (relabelArcValues labels (forestNetworkWeight G))
    (steinerAllArcQueries (steinerForestNetworkSize n h))
  ⟨prices,paid,requests.map (steinerUnaryForestWeightedRequest G h)⟩

/-- The input's ordered paid arcs give exactly the paid forest network. -/
theorem steinerUnaryWeightedForestInput_paid {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let labels := steinerForestNetworkIndex n h
    (steinerUnaryWeightedForestInput G h requests).paid.toFinset =
      (forestNetworkPriced G (heightForest G h)).map (labels.prodCongr labels).toEmbedding :=
  forestOrderedArcRows_exact _

private theorem forestPaidWeight_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    {arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h}
    (present : arc ∈ forestNetworkPriced G (heightForest G h)) : forestNetworkWeight G arc ≤ n := by
  obtain ⟨e,member,rfl⟩ := mem_map.mp present
  have distance := (hops_spec (heightForest_edge_spec (mem_filter.mp member).1).2).1
  rw [Fintype.card_fin] at distance
  exact distance

/-- All supplied prices lie in the original unit-graph distance range. -/
theorem steinerUnaryWeightedForestInput_price_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    ∀ row ∈ (steinerUnaryWeightedForestInput G h requests).prices, row.2.getD 0 ≤ n := by
  let labels := steinerForestNetworkIndex n h
  let input := steinerUnaryWeightedForestInput G h requests
  intro row present
  change row ∈ steinerWeightedPricePackets input.paid (relabelArcValues labels (forestNetworkWeight G))
    (steinerAllArcQueries (steinerForestNetworkSize n h)) at present
  obtain ⟨arc,_,rfl⟩ := List.mem_map.mp present
  by_cases paid : arc ∈ input.paid
  · have original : (labels.prodCongr labels).symm arc ∈ forestNetworkPriced G (heightForest G h) := by
      have mapped := List.mem_toFinset.mpr paid
      rw [steinerUnaryWeightedForestInput_paid] at mapped
      exact mem_map_equiv.mp mapped
    simp only [paid,ite_true,Option.getD_some]
    exact forestPaidWeight_le G h original
  · simp [paid]

/-- The zero-start weighted component yields the original forest's cuts and final charges in its finite labels. -/
theorem steinerUnaryWeightedForestTrace_refines {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let labels := steinerForestNetworkIndex n h
    let input := steinerUnaryWeightedForestInput G h requests
    let paid := forestNetworkPriced G (heightForest G h)
    let weight := forestNetworkWeight G
    let reference := weightedNetworkRun paid weight (requests.map (forestNetworkDemand G h)) (fun _ => 0)
    let out := steinerWeightedStoredTraceFromZeroRows input.paid input.prices input.requests
    let total := steinerWeightedPriceTotal input.prices
    let rounds := requests.length*weightedCoverFuel paid weight
    out.1.map BinaryWeightedPairRow.arc = steinerAllArcQueries (steinerForestNetworkSize n h) ∧
    (∀ row ∈ out.1, row.Encodes input.paid.toFinset (relabelArcValues labels weight)
      (relabelArcValues labels reference.1) steinerWeightedFinVertexCode total (total+rounds*(1+rounds+1))) ∧
    (∀ row ∈ out.1, row.ChargeWidths rounds (1+rounds)) ∧
    out.2.map List.toFinset = reference.2.map (fun cut => cut.map (labels.prodCongr labels).toEmbedding) := by
  let labels := steinerForestNetworkIndex n h
  let input := steinerUnaryWeightedForestInput G h requests
  let paid := forestNetworkPriced G (heightForest G h)
  let weight := forestNetworkWeight (height := h) G
  let weights := relabelArcValues labels weight
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  have paidEq : input.paid.toFinset = paid.map (labels.prodCongr labels).toEmbedding :=
    steinerUnaryWeightedForestInput_paid G h requests
  have paidSimple : input.paid.Nodup := forestOrderedArcRows_nodup _
  have positive : ∀ e ∈ input.paid.toFinset, 0 < weights e := by
    intro e member
    rw [paidEq] at member
    exact forestNetworkPriced_positive G (heightForest G h) _ (mem_map_equiv.mp member)
  have requestEq : input.requests.map WeightedNetworkRequestRows.reference =
      (requests.map (forestNetworkDemand G h)).map (WeightedNetworkDemand.relabel labels) := by
    simp only [input,steinerUnaryWeightedForestInput,List.map_map,Function.comp_def,steinerUnaryForestWeightedRequest_ref,labels]
  have length : input.requests.length = requests.length := List.length_map ..
  have roundEq : weightedCoverFuel input.paid.toFinset weights = weightedCoverFuel paid weight := by
    rw [paidEq,weightedCoverFuel_relabel]
  have relabeled :
      weightedNetworkRun input.paid.toFinset weights (input.requests.map WeightedNetworkRequestRows.reference) (fun _ => 0) =
        (relabelArcValues labels (weightedNetworkRun paid weight (requests.map (forestNetworkDemand G h)) (fun _ => 0)).1,
          (weightedNetworkRun paid weight (requests.map (forestNetworkDemand G h)) (fun _ => 0)).2.map
            (fun cut => cut.map (labels.prodCongr labels).toEmbedding)) := by
    rw [paidEq,requestEq]
    exact weightedNetworkRun_relabel labels paid (requests.map (forestNetworkDemand G h)) weight (fun _ => 0)
  have correct := steinerWeightedStoredTraceFromZeroRows_refines input.paid paidSimple weights positive keys
    (steinerAllArcQueries_nodup _) steinerAllArcQueries_cover input.requests
  dsimp only at correct
  rw [relabeled,length,roundEq] at correct
  exact correct

/-- The complete unary price matrix, shared paid arcs, and all free attachments. -/
def steinerUnaryWeightedForestFrameBound (n labels requests : ℕ) : ℕ :=
  labels*labels*(2*labels+n+5) +
    (labels*labels*(2*labels+2)+labels+3+requests*(2*labels+3+labels*labels*(2*labels+2)))

/-- The prepared weighted input is polynomial in the original graph size and demand count at fixed height. -/
theorem steinerUnaryWeightedForestFrame_length_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput G h requests
    (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests).length ≤
      steinerUnaryWeightedForestFrameBound n (6*n*(n+1)^h) requests.length := by
  let labels := steinerForestNetworkSize n h
  let prepared := steinerUnaryWeightedForestInput G h requests
  have priceCount : prepared.prices.length = labels*labels := by
    change ((steinerWeightedPricePackets _ _ (steinerAllArcQueries labels))).length = _
    exact (List.length_map ..).trans (steinerAllArcQueries_length labels)
  have paidCount : prepared.paid.length ≤ labels*labels := forestOrderedArcRows_length_le _
  have requestCount : prepared.requests.length = requests.length := List.length_map ..
  have free (request : WeightedNetworkRequestRows (SteinerIndexedForestVertex n h)) (member : request ∈ prepared.requests) :
      request.free.length ≤ labels*labels := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp member
    exact forestOrderedArcRows_length_le _
  have prices := encodeSteinerUnaryWeightedPrices_length_le prepared.prices n (steinerUnaryWeightedForestInput_price_le G h requests)
  rw [priceCount] at prices
  have suffix := encodeSteinerUnaryWeightedSharedTraceSuffix_length_le prepared.paid prepared.requests (labels*labels) free
  rw [requestCount] at suffix
  have short : (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests).length ≤
      steinerUnaryWeightedForestFrameBound n labels requests.length := by
    simp only [encodeSteinerUnaryWeightedNativeTrace,encodeSteinerUnaryWeightedBoot,List.length_append,List.length_map,
      steinerUnaryWeightedForestFrameBound]
    apply Nat.add_le_add prices (suffix.trans ?_)
    have bytes := Nat.mul_le_mul_right (2*labels+2) paidCount
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right bytes labels) 3) _
  apply short.trans
  have size := steinerForestNetworkSize_le n h
  unfold steinerUnaryWeightedForestFrameBound
  gcongr

/-- The weighted run has a polynomial clock in the original dimensions when given these prepared forest packets. -/
noncomputable def steinerUnaryWeightedForestTrace_run {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput G h requests
    let frame := encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests
    TM2OutputsInTime steinerUnaryWeightedNativeTraceMachine frame
      (some (steinerUnaryWeightedNativeTraceAnswer prepared.prices prepared.paid prepared.requests))
      (steinerUnaryWeightedNativeTraceClock.eval (steinerUnaryWeightedForestFrameBound n (6*n*(n+1)^h) requests.length)) := by
  let prepared := steinerUnaryWeightedForestInput G h requests
  have run := steinerUnaryWeightedNativeTraceMachine_run prepared.prices prepared.paid prepared.requests
  have monotoneClock : Monotone steinerUnaryWeightedNativeTraceClock.eval := by
    intro a b ordered
    change steinerUnaryWeightedNativeTraceClock.eval a ≤ steinerUnaryWeightedNativeTraceClock.eval b
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (monotoneClock (steinerUnaryWeightedForestFrame_length_le G h requests))⟩

end OnlineReachabilityPreservers
