import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedControlsMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedInitialTableMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredTraceMachine
import OnlineReachabilityPreservers.SteinerBinaryForestLabelsWork

/-! Relate an exact paid-cost table and its controls to the zero-start weighted trace. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Use the prescribed key order and place a price only on paid arcs. -/
def steinerWeightedPricePackets {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) : List ((Fin n × Fin n) × Option ℕ) :=
  keys.map fun arc => (arc,if arc ∈ arcs then some (weight arc) else none)

/-- Convert a present price to its exact low-first word at its own width. -/
def steinerWeightedPriceWords {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    List ((Fin n × Fin n) × Option (List Bool)) :=
  prices.map fun (arc,price) => (arc,price.map Nat.bits)

/-- Sum all present prices in the supplied table. -/
def steinerWeightedPriceTotal {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : ℕ :=
  (prices.map fun packet => packet.2.getD 0).sum

private theorem weightedPriceTotal_filter {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) (simple : keys.Nodup) :
    steinerWeightedPriceTotal (steinerWeightedPricePackets arcs weight keys) =
      ∑ e ∈ keys.toFinset.filter (· ∈ arcs.toFinset), weight e := by
  induction keys with
  | nil => simp [steinerWeightedPricePackets,steinerWeightedPriceTotal]
  | cons arc keys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp simple
    have clean : arc ∉ keys.toFinset.filter (· ∈ arcs.toFinset) := fun member =>
      fresh (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
    have total := ih tail
    change ((if arc ∈ arcs then some (weight arc) else none).getD 0) +
      steinerWeightedPriceTotal (steinerWeightedPricePackets arcs weight keys) = _
    rw [total,List.toFinset_cons,Finset.filter_insert]
    by_cases paid : arc ∈ arcs
    · simp only [paid,List.mem_toFinset,ite_true,Option.getD_some]
      rw [Finset.sum_insert (by simpa only [List.mem_toFinset] using clean)]
    · simp only [paid,List.mem_toFinset,ite_false,Option.getD_none,Nat.zero_add]

/-- A distinct complete key list counts every paid arc exactly once. -/
theorem steinerWeightedPriceTotal_exact {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) (simple : keys.Nodup) (complete : ∀ arc ∈ arcs, arc ∈ keys) :
    steinerWeightedPriceTotal (steinerWeightedPricePackets arcs weight keys) =
      ∑ e ∈ arcs.toFinset, weight e := by
  rw [weightedPriceTotal_filter arcs weight keys simple]
  have partition : keys.toFinset.filter (· ∈ arcs.toFinset) = arcs.toFinset := by
    ext arc
    simp only [Finset.mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun member => ⟨complete arc member,member⟩⟩
  rw [partition]

/-- The native control frame uses the exact reference scale, ceiling and fuel once all paid keys are present. -/
theorem steinerWeightedPriceControls_exact {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) (simple : keys.Nodup) (complete : ∀ arc ∈ arcs, arc ∈ keys) :
    let supply := weightedCoverScale arcs.toFinset weight
    let fuel := weightedCoverFuel arcs.toFinset weight
    steinerUnaryWeightedControlsAnswer (steinerWeightedPriceTotal (steinerWeightedPricePackets arcs weight keys)) =
      encodeSteinerUnaryWeightedControls fuel++none::(supply.bits.map some++none::encodeSteinerUnaryWeightedControls supply) := by
  dsimp only
  rw [steinerWeightedPriceTotal_exact arcs weight keys simple complete]
  simp only [steinerUnaryWeightedControlsAnswer,steinerWeightedFuel_eq,weightedCoverFuel,weightedCoverScale]

/-- Label a native vertex by the canonical binary word of its index. -/
def steinerWeightedFinVertexCode {n : ℕ} (v : Fin n) : List Bool := v.val.bits

private theorem steinerWeightedFinVertexCode_injective (n : ℕ) : Function.Injective (@steinerWeightedFinVertexCode n) := by
  intro source target equal
  apply Fin.ext
  simpa only [steinerWeightedFinVertexCode,steinerUnaryBinaryWord_value] using congrArg binaryWordValue equal

private theorem steinerWeightedFinVertexCode_bound {n : ℕ} (v : Fin n) : (steinerWeightedFinVertexCode v).length ≤ n := by
  rw [steinerWeightedFinVertexCode,Nat.size_eq_bits_len]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans v.isLt.le

/-- Use the canonical size of each price word in the zero-charge table. -/
def steinerWeightedInitialRowsFromPrices {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    List (BinaryWeightedPairRow (Fin n)) :=
  steinerWeightedInitialCostRows steinerWeightedFinVertexCode (steinerWeightedPriceWords prices)

private theorem weightedInitialPriceRowKeys {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) :
    (steinerWeightedInitialRowsFromPrices (steinerWeightedPricePackets arcs weight keys)).map BinaryWeightedPairRow.arc = keys := by
  simp only [steinerWeightedInitialRowsFromPrices,steinerWeightedInitialCostRows,steinerWeightedPriceWords,
    steinerWeightedPricePackets,List.map_map,Function.comp_def]
  exact List.map_id keys

private theorem weightedInitialPriceRowState {n : ℕ} (arcs : List (Fin n × Fin n)) (weight : (Fin n × Fin n) → ℕ)
    (keys : List (Fin n × Fin n)) (row : BinaryWeightedPairRow (Fin n))
    (member : row ∈ steinerWeightedInitialRowsFromPrices (steinerWeightedPricePackets arcs weight keys)) :
    let total := ∑ e ∈ arcs.toFinset, weight e
    row.Encodes arcs.toFinset weight (fun _ => 0) steinerWeightedFinVertexCode total total ∧ row.ChargeWidths 0 1 := by
  simp only [steinerWeightedInitialRowsFromPrices,steinerWeightedInitialCostRows,steinerWeightedPriceWords,
    steinerWeightedPricePackets,List.map_map,Function.comp_def] at member
  obtain ⟨arc,_,rfl⟩ := List.mem_map.mp member
  by_cases paid : arc ∈ arcs.toFinset
  · have present := List.mem_toFinset.mp paid
    simp only [present,ite_true,Option.map_some]
    let word := (weight arc).bits
    let load := (binaryWeightedLoadZeroWithWork word).1
    have value : binaryWordValue word = weight arc := steinerUnaryBinaryWord_value _
    have state : load.Encodes (weight arc) 0 :=
      value ▸ (binaryWeightedLoadZeroWithWork_spec word).1
    have costBound : weight arc ≤ ∑ e ∈ arcs.toFinset, weight e :=
      Finset.single_le_sum (fun e _ => Nat.zero_le (weight e)) paid
    have width : word.length ≤ ∑ e ∈ arcs.toFinset, weight e := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans costBound
    refine ⟨⟨rfl,fun _ => ⟨word,load,rfl,value,state,width,width⟩,fun absent => (absent paid).elim⟩,?_⟩
    intro c s equality
    change some (word,load) = some (c,s) at equality
    cases equality
    exact ⟨le_rfl,le_rfl⟩
  · have absent : arc ∉ arcs := fun present => paid (List.mem_toFinset.mpr present)
    simp only [absent,ite_false,Option.map_none]
    exact ⟨⟨rfl,fun impossible => (paid impossible).elim,fun _ => rfl⟩,by simp [BinaryWeightedPairRow.ChargeWidths]⟩

/-- The zero-start model derives its binary ceiling and unary allowances from the actual price table. -/
def steinerWeightedStoredTraceFromZeroRows {n : ℕ} (arcs : List (Fin n × Fin n))
    (prices : List ((Fin n × Fin n) × Option ℕ)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    List (BinaryWeightedPairRow (Fin n)) × List (List (Fin n × Fin n)) :=
  let total := steinerWeightedPriceTotal prices
  let scale := max 1 total
  let fuel := (scale.log2+1)*total+1
  steinerWeightedStoredTraceRows arcs scale.bits scale fuel requests (steinerWeightedInitialRowsFromPrices prices)

/-- Complete priced records give the reference run from zero, with the exact chronological cut sets. -/
theorem steinerWeightedStoredTraceFromZeroRows_refines {n : ℕ} (arcs : List (Fin n × Fin n)) (simple : arcs.Nodup)
    (weight : (Fin n × Fin n) → ℕ) (positive : ∀ e ∈ arcs.toFinset, 0 < weight e)
    (keys : List (Fin n × Fin n)) (keyOrder : keys.Nodup) (complete : ∀ e, e ∈ keys)
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let prices := steinerWeightedPricePackets arcs weight keys
    let total := steinerWeightedPriceTotal prices
    let rounds := requests.length*weightedCoverFuel arcs.toFinset weight
    let reference := weightedNetworkRun arcs.toFinset weight (requests.map WeightedNetworkRequestRows.reference) (fun _ => 0)
    let out := steinerWeightedStoredTraceFromZeroRows arcs prices requests
    out.1.map BinaryWeightedPairRow.arc = keys ∧
    (∀ row ∈ out.1, row.Encodes arcs.toFinset weight reference.1 steinerWeightedFinVertexCode total (total+rounds*(1+rounds+1))) ∧
    (∀ row ∈ out.1, row.ChargeWidths rounds (1+rounds)) ∧ out.2.map List.toFinset = reference.2 := by
  let prices := steinerWeightedPricePackets arcs weight keys
  let total := steinerWeightedPriceTotal prices
  let scale := max 1 total
  let fuel := (scale.log2+1)*total+1
  let rows := steinerWeightedInitialRowsFromPrices prices
  have totalExact : total = ∑ e ∈ arcs.toFinset, weight e :=
    steinerWeightedPriceTotal_exact arcs weight keys keyOrder (fun e _ => complete e)
  have scaleExact : scale = weightedCoverScale arcs.toFinset weight := by
    unfold weightedCoverScale
    exact congrArg (max 1) totalExact
  have fuelExact : fuel = weightedCoverFuel arcs.toFinset weight := by
    change (scale.log2+1)*total+1 = _
    rw [weightedCoverFuel,scaleExact,totalExact]
  have order : rows.map BinaryWeightedPairRow.arc = keys := weightedInitialPriceRowKeys arcs weight keys
  have all : ∀ e, e ∈ rows.map BinaryWeightedPairRow.arc := fun e => order.symm ▸ complete e
  have data (row : BinaryWeightedPairRow (Fin n)) (present : row ∈ rows) :
      row.Encodes arcs.toFinset weight (fun _ => 0) steinerWeightedFinVertexCode total total ∧ row.ChargeWidths 0 1 := by
    rw [totalExact]
    exact weightedInitialPriceRowState arcs weight keys row present
  obtain ⟨lastKeys,lastStates,lastWidths,cuts⟩ := steinerWeightedStoredTraceRows_refines arcs simple weight (fun _ => 0)
    positive scale fuel scaleExact fuelExact scale.bits (steinerUnaryBinaryWord_value scale) steinerWeightedFinVertexCode
    (steinerWeightedFinVertexCode_injective n) steinerWeightedFinVertexCode_bound rows all (fun r hr => (data r hr).1) (fun r hr => (data r hr).2) requests
  change (steinerWeightedStoredTraceRows arcs scale.bits scale fuel requests rows).1.map BinaryWeightedPairRow.arc = _ at lastKeys
  rw [order] at lastKeys
  refine ⟨lastKeys,?_,?_,cuts⟩
  · simpa only [steinerWeightedStoredTraceFromZeroRows,← fuelExact] using lastStates
  · simpa only [steinerWeightedStoredTraceFromZeroRows,← fuelExact,Nat.zero_add] using lastWidths

/-- In the original unit-cost graph, the paid total and unary reference fuel are polynomial at fixed forest height. -/
theorem steinerForestWeightedUnaryControls_le {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :
    let paid := forestNetworkPriced G (heightForest G height)
    let F := 2*n*(n+1)^height
    let B := 1+n*F^2
    (∑ e ∈ paid, forestNetworkWeight G e) ≤ B ∧ weightedCoverScale paid (forestNetworkWeight G) ≤ B ∧
      weightedCoverFuel paid (forestNetworkWeight G) ≤ (B+1)*B+1 := by
  let paid := forestNetworkPriced G (heightForest G height)
  let F := 2*n*(n+1)^height
  let B := 1+n*F^2
  let cost := forestNetworkWeight (height := height) G
  let total := ∑ e ∈ paid, cost e
  have forest : Fintype.card (HeightForestVertex (Fin n) height) ≤ F := by
    simp only [F,HeightForestVertex,Fintype.card_lex,Fintype.card_prod,Fintype.card_bool,
      ← heightLexBlockCount_card,Fintype.card_fin]
    rw [← Nat.mul_assoc,Nat.mul_comm n 2]
    exact Nat.mul_le_mul_left _ (heightLexBlockCount_le_pow n height)
  have scale : weightedCoverScale paid cost ≤ B := by
    have bound := forestNetworkScale_le G height
    rw [Fintype.card_fin] at bound
    refine bound.trans (max_le (Nat.le_add_right _ _) ?_)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left forest 2)).trans (Nat.le_add_left _ _)
  have totalBound : total ≤ B := (le_max_right 1 total).trans scale
  have logBound := (Nat.log2_le_self (weightedCoverScale paid cost)).trans scale
  refine ⟨totalBound,scale,?_⟩
  change (weightedCoverScale paid cost).log2.succ*total+1 ≤ _
  gcongr
  exact Nat.succ_le_succ logBound

/-- The native control frame for the priced forest is polynomial in the original vertex count at fixed height. -/
theorem steinerForestWeightedControlFrame_length_le {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :
    let paid := forestNetworkPriced G (heightForest G height)
    let B := 1+n*(2*n*(n+1)^height)^2
    (steinerUnaryWeightedControlsAnswer (∑ e ∈ paid, forestNetworkWeight G e)).length ≤ B^2+2*B+5 := by
  have total := (steinerForestWeightedUnaryControls_le G height).1
  apply (steinerUnaryWeightedControlsAnswer_length_le _).trans
  gcongr

end OnlineReachabilityPreservers
