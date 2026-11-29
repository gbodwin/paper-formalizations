import OnlineReachabilityPreservers.SteinerEarlyRound
import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredCapacitiesMachine

/-! Interpret the signed native table as the original forest's clipped rounding units. -/

namespace OnlineReachabilityPreservers

open Finset Turing

/-- The rounding context keeps exactly the intrinsically free links in canonical key order. -/
def steinerForestIndexedIntrinsicFreeRows {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    List (SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h) :=
  let labels := steinerForestNetworkIndex n h
  let free := (forestNetworkZero G h).map (labels.prodCongr labels).toEmbedding
  (steinerAllArcQueries (steinerForestNetworkSize n h)).filter fun key => decide (key ∈ free)

theorem steinerForestIndexedIntrinsicFreeRows_exact {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    let labels := steinerForestNetworkIndex n h
    (steinerForestIndexedIntrinsicFreeRows G h).toFinset = (forestNetworkZero G h).map (labels.prodCongr labels).toEmbedding := by
  ext key
  simp only [steinerForestIndexedIntrinsicFreeRows,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right (steinerAllArcQueries_cover key)

/-- The original startup mask provides the one free column used during rounding. -/
def steinerForestIntrinsicFreeSelection {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) : List SteinerForestFreeRow :=
  let labels := steinerForestNetworkIndex n h
  (steinerAllArcQueries (steinerForestNetworkSize n h)).map fun key =>
    ⟨steinerUnaryArcValues key,decide ((labels.prodCongr labels).symm key ∈ forestNetworkZero G h),false,false⟩

theorem steinerForestIntrinsicFreeSelection_mask {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    (steinerForestIntrinsicFreeSelection G h).map SteinerForestFreeRow.intrinsic =
      steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h) := by
  rw [steinerForestOrderedCopiedWeights_zero]
  simp only [steinerForestIntrinsicFreeSelection,List.map_map]
  rfl

/-- Selecting the intrinsic column prints the exact free keys for the capacity context. -/
theorem steinerForestIntrinsicFreeSelection_answer {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    steinerUnaryForestFreeRowsAnswer (steinerForestIntrinsicFreeSelection G h) =
      (encodeSteinerUnaryArcRows ((steinerForestIndexedIntrinsicFreeRows G h).map steinerUnaryArcValues)).map Sum.inr := by
  let labels := steinerForestNetworkIndex n h
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  let marked : SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h → SteinerForestFreeRow :=
    fun key => ⟨steinerUnaryArcValues key,decide ((labels.prodCongr labels).symm key ∈ forestNetworkZero G h),false,false⟩
  change (encodeSteinerUnaryArcRows (((keys.map marked).filter SteinerForestFreeRow.keep).map SteinerForestFreeRow.ranks)).map
    Sum.inr = _
  rw [List.filter_map,List.map_map]
  have selected : keys.filter (fun key => (marked key).keep) = steinerForestIndexedIntrinsicFreeRows G h := by
    apply List.filter_congr
    intro key _
    change (decide ((labels.prodCongr labels).symm key ∈ forestNetworkZero G h) || false || false) =
      decide (key ∈ (forestNetworkZero G h).map (labels.prodCongr labels).toEmbedding)
    simp only [Bool.or_false,Finset.mem_map_equiv]
  change (encodeSteinerUnaryArcRows ((keys.filter (fun key => (marked key).keep)).map steinerUnaryArcValues)).map Sum.inr = _
  rw [selected]

/-- The sum of the exact native prices determines the same scale as the rounding algorithm. -/
theorem steinerForestScale_eq_priceTotal {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput G h requests
    max 1 (steinerWeightedPriceTotal prepared.prices) = forestScale G h := by
  let labels := steinerForestNetworkIndex n h
  let prepared := steinerUnaryWeightedForestInput G h requests
  let weight := forestNetworkWeight (height := h) G
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  have total : steinerWeightedPriceTotal prepared.prices = ∑ key ∈ prepared.paid.toFinset, relabelArcValues labels weight key :=
    steinerWeightedPriceTotal_exact prepared.paid (relabelArcValues labels weight) keys (steinerAllArcQueries_nodup _)
      (fun key _ => steinerAllArcQueries_cover key)
  change max 1 (steinerWeightedPriceTotal prepared.prices) = _
  rw [total]
  change weightedCoverScale prepared.paid.toFinset (relabelArcValues labels weight) = forestScale G h
  rw [show prepared.paid.toFinset = _ from steinerUnaryWeightedForestInput_paid G h requests]
  exact weightedCoverScale_relabel labels _ weight

/-- The intrinsic units are the integral capacities with only the graph's permanent free links. -/
def steinerForestIntrinsicUnits {n h : ℕ} (G : Arcs (Fin n))
    (charges : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h → ℕ) (scale : ℕ)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) : ℕ :=
  if arc ∈ forestNetworkZero G h then scale else
    if arc ∈ forestNetworkPriced G (heightForest G h) then roundedWeightedCapacity (forestNetworkWeight G arc) (charges arc) else 0

/-- Intrinsic units on copied pairs are the precise units queried by forest rounding. -/
theorem steinerForestIntrinsicUnits_copied {n h : ℕ} (G : Arcs (Fin n))
    (charges : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h → ℕ) (scale : ℕ)
    (e : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) :
    steinerForestIntrinsicUnits G charges scale (forestNetworkCopy.prodMap forestNetworkCopy e) =
      forestMetricUnits G charges scale e := by
  let copy : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h ↪
      ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h := forestNetworkCopy.prodMap forestNetworkCopy
  have free : copy e ∈ forestNetworkZero G h ↔ e ∈ heightForest G h ∧ heightForestWeight G e = 0 := by
    simp only [forestNetworkZero,mem_map,mem_filter]
    exact ⟨fun ⟨a,good,eq⟩ => copy.injective eq ▸ good,fun good => ⟨e,good,rfl⟩⟩
  have paid : copy e ∈ forestNetworkPriced G (heightForest G h) ↔ e ∈ heightForest G h ∧ 0 < heightForestWeight G e := by
    simp only [forestNetworkPriced,mem_map,mem_filter]
    exact ⟨fun ⟨a,good,eq⟩ => copy.injective eq ▸ good,fun good => ⟨e,good,rfl⟩⟩
  have cost : forestNetworkWeight G (copy e) = heightForestWeight G e := rfl
  change steinerForestIntrinsicUnits G charges scale (copy e) = _
  by_cases present : e ∈ heightForest G h
  · by_cases zero : heightForestWeight G e = 0
    · have freeLink := free.mpr ⟨present,zero⟩
      rw [steinerForestIntrinsicUnits,ite_eq_left freeLink,forestMetricUnits,ite_eq_left present,ite_eq_left zero]
    · have notFree : copy e ∉ forestNetworkZero G h := fun member => zero (free.mp member).2
      have paidLink := paid.mpr ⟨present,Nat.pos_of_ne_zero zero⟩
      rw [steinerForestIntrinsicUnits,ite_eq_right notFree,ite_eq_left paidLink,cost,forestMetricUnits,ite_eq_left present,ite_eq_right zero]
  · have notFree : copy e ∉ forestNetworkZero G h := fun member => present (free.mp member).1
    have notPaid : copy e ∉ forestNetworkPriced G (heightForest G h) := fun member => present (paid.mp member).1
    rw [steinerForestIntrinsicUnits,ite_eq_right notFree,ite_eq_right notPaid,forestMetricUnits,ite_eq_right present]

/-- The ordered capacity rows produced from the exact weighted trace and the intrinsic context. -/
def steinerForestIntrinsicCapacityRows {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    List (BinaryCapacityFlowRow (SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h)) :=
  let prepared := steinerUnaryWeightedForestInput G h requests
  let final := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
  let scale := forestScale G h
  steinerWeightedCapacitySignedRows (steinerForestIndexedIntrinsicFreeRows G h) scale.bits scale final

private theorem intrinsicCapacityVertexCode_injective (n : ℕ) : Function.Injective (@steinerWeightedFinVertexCode n) := by
  intro a b equal
  apply Fin.ext
  simpa only [steinerWeightedFinVertexCode,steinerUnaryBinaryWord_value] using congrArg binaryWordValue equal

private theorem intrinsicCapacityVertexCode_length {n : ℕ} (a : Fin n) : (steinerWeightedFinVertexCode a).length ≤ n := by
  rw [steinerWeightedFinVertexCode,Nat.size_eq_bits_len]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans a.isLt.le

/-- Every signed row retains its key and gives the original clipped intrinsic units after relabeling. -/
theorem steinerForestIntrinsicCapacityRows_values {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    let labels := steinerForestNetworkIndex n h
    let scale := forestScale G h
    let charges := (forestFractionalRun G h requests).1
    (steinerForestIntrinsicCapacityRows G h requests).map (fun row => (row.arc,binaryWordValue row.capacity)) =
      (steinerAllArcQueries (steinerForestNetworkSize n h)).map (fun key =>
        (key,min (steinerForestIntrinsicUnits G charges scale ((labels.prodCongr labels).symm key)) scale)) := by
  let labels := steinerForestNetworkIndex n h
  let prepared := steinerUnaryWeightedForestInput G h requests
  let paid := forestNetworkPriced G (heightForest G h)
  let weight := forestNetworkWeight (height := h) G
  let free := steinerForestIndexedIntrinsicFreeRows G h
  let scale := forestScale G h
  let charges := (forestFractionalRun G h requests).1
  let final := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
  let values := steinerForestIntrinsicUnits G charges scale
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  have paidExact : prepared.paid.toFinset = paid.map (labels.prodCongr labels).toEmbedding :=
    steinerUnaryWeightedForestInput_paid G h requests
  have freeExact : free.toFinset = (forestNetworkZero G h).map (labels.prodCongr labels).toEmbedding :=
    steinerForestIndexedIntrinsicFreeRows_exact G h
  have pos (key : SteinerIndexedForestVertex n h × SteinerIndexedForestVertex n h) (member : key ∈ prepared.paid.toFinset) :
      0 < relabelArcValues labels weight key := by
    rw [paidExact] at member
    exact forestNetworkPriced_positive G (heightForest G h) _ (mem_map_equiv.mp member)
  have keyOrder : final.map BinaryWeightedPairRow.arc = keys := (steinerUnaryWeightedForestTrace_refines G h requests).1
  have value (row : BinaryWeightedPairRow (SteinerIndexedForestVertex n h)) (present : row ∈ final) :
      binaryWordValue (steinerWeightedCapacityWord free scale.bits scale row) = min (values ((labels.prodCongr labels).symm row.arc)) scale := by
    let original := (labels.prodCongr labels).symm row.arc
    have encoded := (steinerUnaryWeightedForestTrace_refines G h requests).2.1 row present
    have exact := (steinerWeightedCapacityWord_value prepared.paid.toFinset (relabelArcValues labels weight)
      (relabelArcValues labels charges) pos free row.arc.1 row.arc.2 scale scale.bits (steinerUnaryBinaryWord_value scale)
      steinerWeightedFinVertexCode (intrinsicCapacityVertexCode_injective _) intrinsicCapacityVertexCode_length row encoded).1
    have inFree : row.arc ∈ free.toFinset ↔ original ∈ forestNetworkZero G h := by rw [freeExact]; exact mem_map_equiv
    have inPaid : row.arc ∈ prepared.paid.toFinset ↔ original ∈ paid := by rw [paidExact]; exact mem_map_equiv
    have intrinsic : weightedNetworkCapacity prepared.paid.toFinset ⟨free.toFinset,row.arc.1,row.arc.2⟩
        (relabelArcValues labels weight) (relabelArcValues labels charges) scale row.arc = (values original : ℤ) := by
      simp only [weightedNetworkCapacity,inFree,inPaid,relabelArcValues,Function.comp_apply,values,steinerForestIntrinsicUnits,
        Nat.cast_ite,Nat.cast_zero,paid,weight]
      rfl
    rw [intrinsic,← Nat.cast_min] at exact
    exact Int.ofNat.inj exact
  simp only [steinerForestIntrinsicCapacityRows,steinerWeightedCapacitySignedRows,steinerZeroFlowRows,List.map_map]
  change (final.map fun row => (row.arc,binaryWordValue (steinerWeightedCapacityWord free scale.bits scale row))) = _
  have rows : (final.map fun row => (row.arc,binaryWordValue (steinerWeightedCapacityWord free scale.bits scale row))) =
      final.map (fun row => (row.arc,min (values ((labels.prodCongr labels).symm row.arc)) scale)) := by
    apply List.map_congr_left
    intro row present
    exact congrArg (Prod.mk row.arc) (value row present)
  rw [rows]
  let units := fun key => (key,min (values ((labels.prodCongr labels).symm key)) scale)
  change final.map (units ∘ BinaryWeightedPairRow.arc) = keys.map units
  rw [← List.map_map,keyOrder]

/-- Every copied forest pair, including an absent pair, occurs with its exact clipped rounding units. -/
theorem steinerForestIntrinsicCapacityRows_copied {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n))
    (e : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) :
    let labels := steinerForestNetworkIndex n h
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy e)
    let scale := forestScale G h
    (key,min (forestMetricUnits G (forestFractionalRun G h requests).1 scale e) scale) ∈
      (steinerForestIntrinsicCapacityRows G h requests).map (fun row => (row.arc,binaryWordValue row.capacity)) := by
  let labels := steinerForestNetworkIndex n h
  let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy e)
  let scale := forestScale G h
  change (key,min (forestMetricUnits G (forestFractionalRun G h requests).1 scale e) scale) ∈ _
  rw [steinerForestIntrinsicCapacityRows_values]
  apply List.mem_map.mpr
  refine ⟨key,steinerAllArcQueries_cover key,?_⟩
  rw [show (labels.prodCongr labels).symm key = forestNetworkCopy.prodMap forestNetworkCopy e from Equiv.symm_apply_apply ..,
    steinerForestIntrinsicUnits_copied]

/-- With the intrinsic context, the native capacity run returns the table interpreted above. -/
noncomputable def steinerUnaryForestIntrinsicCapacitiesMachine_run {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput G h requests
    let final := (steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests).1
    let scale := forestScale G h
    let raw := encodeSteinerUnaryWeightedStoredCapacities (steinerForestIndexedIntrinsicFreeRows G h) scale.bits scale final
    TM2OutputsInTime steinerUnaryWeightedStoredCapacitiesMachine raw
      (some ((encodeSteinerUnaryResidualGraph (steinerForestIntrinsicCapacityRows G h requests)).map Sum.inr))
      (steinerUnaryWeightedStoredCapacitiesClock.eval raw.length) :=
  steinerUnaryWeightedStoredCapacitiesMachine_run (steinerForestIndexedIntrinsicFreeRows G h) (forestScale G h).bits (forestScale G h) _

end OnlineReachabilityPreservers
