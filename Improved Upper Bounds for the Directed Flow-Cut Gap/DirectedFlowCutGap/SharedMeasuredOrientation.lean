import DirectedFlowCutGap.TwoSidedGroupedDistanceCover
import DirectedFlowCutGap.MeasuredThresholdSignatures
import DirectedFlowCutGap.MeasuredGroupedBandFamily
import DirectedFlowCutGap.StoredThresholdCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reverse the already computed all-pairs table rather than search the
transposed graph a second time. -/
namespace DirectedFlowCutGap.SharedMeasuredOrientation

open scoped BigOperators NNRat NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryArithmetic (Bits value)
open RationalEdgeThresholds (Weights weights)
open EdgeFactorOrientation (transpose graph_transpose)
open EdgeFactorReversal (reverseGraph reversePath reversePath_weight)
open RationalSparsestEdgeDistances (distance distance_exact observe)
open MeasuredDistanceCoordinates (Entry build build_value)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open BinaryArithmetic (lessEqual lessEqual_spec)

variable {n : Nat}

private def reverseWeights (w : Weights n) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t => (w.get t).get s

private theorem weights_reverse (w : Weights n) :
    weights (reverseWeights w) = fun e => weights w e.swap := by
  funext ⟨s,t⟩
  simp only [weights,BinaryFractionalWalkOracle.decodeCost,RationalEdgeThresholds.cost,
    reverseWeights,Vector.getElem_ofFn,Vector.get_eq_getElem,Prod.swap_prod_mk]

private theorem edgeDistance_reverse {V : Type} [DecidableEq V]
    (G : Digraph V) (w : V × V → ℝ≥0) (s t : V) :
    edgeDistance (reverseGraph G) (fun e => w e.swap) t s = edgeDistance G w s t := by
  apply le_antisymm
  · rw [le_edgeDistance_iff]
    intro path
    have bound := edgeDistance_le_weight (fun e => w e.swap) (reversePath path)
    simpa only [reversePath_weight] using bound
  · rw [le_edgeDistance_iff]
    intro path
    have bound := edgeDistance_le_weight w (reversePath path)
    have same : (reversePath path).edgeWeight w = path.edgeWeight (fun e => w e.swap) := by
      simpa only [Prod.swap_swap] using reversePath_weight path (fun e => w e.swap)
    rw [same] at bound
    simpa only [EdgeFactorReversal.reverseGraph_reverse] using bound

private theorem observe_injective : Function.Injective observe := by
  intro a b eq
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (ENNReal.coe_ne_top eq.symm)
  | some a =>
    cases b with
    | none => exact False.elim (ENNReal.coe_ne_top eq)
    | some b =>
      have cast := ENNReal.coe_inj.mp eq
      congr 1
      exact_mod_cast cast

private theorem distance_reverse (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    distance (transpose A) (reverseWeights w) (t,s) = distance A w (s,t) := by
  apply observe_injective
  rw [distance_exact,distance_exact,graph_transpose,weights_reverse,edgeDistance_reverse]

theorem period_reverse (w : Weights n) :
    RationalComputedPotential.period (reverseWeights w) = RationalComputedPotential.period w := by
  change (∏ e : Fin n × Fin n, value (reverseWeights w)[e.1.val][e.2.val].den) = _
  simp only [reverseWeights,Vector.getElem_ofFn,Vector.get_eq_getElem]
  exact Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n))
    (fun e => value w[e.1.val][e.2.val].den)

theorem build_reverse (A : Adjacency n) (w : Weights n) (period : Bits) (s t : Fin n) :
    (((build (transpose A) (reverseWeights w) period).1.get t).get s) =
      (((build A w period).1.get s).get t) := by
  rw [build_value,build_value,distance_reverse]

private def swap {A : Type} (rows : Fin n → Fin n → A) : Fin n → Fin n → A := fun s t => rows t s

private def flags (entries : Vector (Vector Entry n) n) : Fin n → Fin n → Bool :=
  fun s t => ((entries.get s).get t).1

private def coordinates (entries : Vector (Vector Entry n) n) : Fin n → Fin n → Nat :=
  fun s t => ((entries.get s).get t).2

private theorem flags_reverse (A : Adjacency n) (w : Weights n) (period : Bits) :
    swap (flags (build A w period).1) = flags (build (transpose A) (reverseWeights w) period).1 := by
  funext s t
  exact congrArg Prod.fst (build_reverse A w period t s).symm

private theorem coordinates_reverse (A : Adjacency n) (w : Weights n) (period : Bits) :
    swap (coordinates (build A w period).1) =
      coordinates (build (transpose A) (reverseWeights w) period).1 := by
  funext s t
  exact congrArg Prod.snd (build_reverse A w period t s).symm

private theorem groupCount_measured (A : Adjacency n) (w : Weights n) (period : Bits) :
    (MeasuredThresholdSignatures.prepare (flags (build A w period).1)).1.2.length =
      DistancePotentialCover.Grouped.groupCount A w := by
  rw [MeasuredThresholdSignatures.prepare_groups]
  exact DistancePotentialCover.Grouped.groupCount_fromFlags A w period

private def compareGroupCounts (forward reverse : Nat) : Bool × Nat :=
  let left := encode forward
  let right := encode reverse
  let result := lessEqual left.1 right.1
  (result.1,left.2+right.2+result.2+8)

private def selectForward (flags : Fin n → Fin n → Bool) : Bool × Nat :=
  let front := MeasuredThresholdSignatures.prepare flags
  let back := MeasuredThresholdSignatures.prepare (swap flags)
  let result := compareGroupCounts front.1.2.length back.1.2.length
  (result.1,front.2+back.2+result.2)

private theorem selectForward_value (flags : Fin n → Fin n → Bool) :
    (selectForward flags).1 =
      decide ((MeasuredThresholdSignatures.prepare flags).1.2.length ≤
        (MeasuredThresholdSignatures.prepare (swap flags)).1.2.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [selectForward,compareGroupCounts,lessEqual_spec,encode_value,decide_eq_true_eq]

def orientationBudget (n : Nat) : Nat :=
  2*MeasuredThresholdSignatures.prepareBudget n+32*(n+1)^2+17*(n+1)+8

private theorem selectForward_paid (flags : Fin n → Fin n → Bool) :
    (selectForward flags).2 ≤ orientationBudget n := by
  let front := MeasuredThresholdSignatures.prepare flags
  let back := MeasuredThresholdSignatures.prepare (swap flags)
  let left := encode front.1.2.length
  let right := encode back.1.2.length
  have first := MeasuredThresholdSignatures.prepare_paid flags
  have second := MeasuredThresholdSignatures.prepare_paid (swap flags)
  have frontFit := (Nat.size_le_size (MeasuredThresholdSignatures.groupCount_le flags)).trans
    (BinaryNaturalOperations.size_le_self n)
  have backFit := (Nat.size_le_size (MeasuredThresholdSignatures.groupCount_le (swap flags))).trans
    (BinaryNaturalOperations.size_le_self n)
  have leftPaid := (encode_paid front.1.2.length).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right frontFit 1) 2))
  have rightPaid := (encode_paid back.1.2.length).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right backFit 1) 2))
  have leftFit : left.1.length ≤ n := by
    simpa only [left,encode_bits,Nat.size_eq_bits_len,front] using frontFit
  have rightFit : right.1.length ≤ n := by
    simpa only [right,encode_bits,Nat.size_eq_bits_len,back] using backFit
  have compare := (lessEqual_spec left.1 right.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le leftFit rightFit) 1))
  change front.2 ≤ _ at first
  change back.2 ≤ _ at second
  change left.2 ≤ _ at leftPaid
  change right.2 ≤ _ at rightPaid
  change front.2+back.2+(left.2+right.2+(lessEqual left.1 right.1).2+8) ≤ _
  unfold orientationBudget
  omega

private def restore (cut : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  cut.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

private def restoreWork (n : Nat) (cut : Finset (Fin n × Fin n)) : Nat :=
  4*cut.card+3

private def transposeWork (n : Nat) : Nat := 8*n*n+4*n+4

def familyRows {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) : List (GroupedCutRows n) × Nat :=
  let directed := selectForward (flags entries)
  if directed.1 then
    let cuts := MeasuredGroupedBandFamily.familyRows A period periodValue periodEq positive
      (flags entries) (coordinates entries)
    (cuts.1,directed.2+cuts.2+4)
  else
    let cuts := MeasuredGroupedBandFamily.familyRows (transpose A) period periodValue periodEq positive
      (swap (flags entries)) (swap (coordinates entries))
    (cuts.1.map GroupedCutRows.reverse,
      directed.2+transposeWork n+cuts.2+(cuts.1.map fun row => 4*row.arcs.length+3).sum+4)

/-- Keep the chosen orientation's threshold groups after comparing the
counts. Only the original preparation for each orientation is charged. -/
def familyRowsWithRetainedGroups {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) : List (GroupedCutRows n) × Nat :=
  let front := MeasuredThresholdSignatures.prepare (flags entries)
  let back := MeasuredThresholdSignatures.prepare (swap (flags entries))
  let directed := compareGroupCounts front.1.2.length back.1.2.length
  let grouping := front.2+back.2+directed.2
  if directed.1 then
    let cuts := MeasuredGroupedBandFamily.familyRowsFromGroups A period periodValue periodEq positive
      front.1 (coordinates entries)
    (cuts.1,grouping+cuts.2+4)
  else
    let cuts := MeasuredGroupedBandFamily.familyRowsFromGroups (transpose A) period periodValue periodEq positive
      back.1 (swap (coordinates entries))
    (cuts.1.map GroupedCutRows.reverse,
      grouping+transposeWork n+cuts.2+(cuts.1.map fun row => 4*row.arcs.length+3).sum+4)

theorem familyRowsWithRetainedGroups_refines {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) :
    (familyRowsWithRetainedGroups A period periodValue periodEq positive entries).1 =
        (familyRows A period periodValue periodEq positive entries).1 ∧
    (familyRowsWithRetainedGroups A period periodValue periodEq positive entries).2 ≤
        (familyRows A period periodValue periodEq positive entries).2 := by
  unfold familyRowsWithRetainedGroups familyRows selectForward MeasuredGroupedBandFamily.familyRows
  dsimp only
  let front := MeasuredThresholdSignatures.prepare (flags entries)
  let back := MeasuredThresholdSignatures.prepare (swap (flags entries))
  by_cases forward : (compareGroupCounts front.1.2.length back.1.2.length).1 = true
  · simp only [front,back] at forward
    simp only [ite_eq_left forward,true_and]
    omega
  · simp only [front,back] at forward
    simp only [ite_eq_right forward,true_and]
    omega

def storedEntryOverhead (n width : Nat) : Nat :=
  StoredThresholdCoordinates.prepareBudget n width+
    2*(n*(n*StoredThresholdCoordinates.flagBudget n width))+
      n*(n*(n*StoredThresholdCoordinates.coordinateBudget n width))

/-- Use the represented threshold-coordinate bank for both orientation
scans and for the clipped minima of the selected orientation. -/
def familyRowsWithStoredEntries {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) : List (GroupedCutRows n) × Nat :=
  let stored := StoredThresholdCoordinates.prepare entries
  let flag := StoredThresholdCoordinates.flag (n := n) stored.1
  let coordinate := StoredThresholdCoordinates.coordinate (n := n) stored.1
  let front := MeasuredThresholdSignatures.prepareCharged flag
  let back := MeasuredThresholdSignatures.prepareCharged (swap flag)
  let directed := compareGroupCounts front.1.2.length back.1.2.length
  let grouping := stored.2+front.2+back.2+directed.2
  if directed.1 then
    let cuts := MeasuredGroupedBandFamily.familyRowsFromGroupsCharged A period periodValue periodEq positive front.1 coordinate
    (cuts.1,grouping+cuts.2+4)
  else
    let cuts := MeasuredGroupedBandFamily.familyRowsFromGroupsCharged (transpose A) period periodValue periodEq positive
      back.1 (swap coordinate)
    (cuts.1.map GroupedCutRows.reverse,
      grouping+transposeWork n+cuts.2+(cuts.1.map fun row => 4*row.arcs.length+3).sum+4)

theorem familyRowsWithStoredEntries_refines {n width : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) (dimension : n.size ≤ width)
    (fits : ∀ u v : Fin n, ((entries.get u).get v).2.size ≤ width) :
    (familyRowsWithStoredEntries A period periodValue periodEq positive entries).1 =
        (familyRowsWithRetainedGroups A period periodValue periodEq positive entries).1 ∧
    (familyRowsWithStoredEntries A period periodValue periodEq positive entries).2 ≤
        (familyRowsWithRetainedGroups A period periodValue periodEq positive entries).2+storedEntryOverhead n width := by
  let stored := StoredThresholdCoordinates.prepare entries
  let flag := StoredThresholdCoordinates.flag (n := n) stored.1
  let coordinate := StoredThresholdCoordinates.coordinate (n := n) stored.1
  have setup := StoredThresholdCoordinates.prepare_paid entries fits
  have flagExact : (fun u v => (flag u v).1) = flags entries := by
    funext u v
    exact (StoredThresholdCoordinates.flag_spec entries u v dimension fits).1
  have coordinateExact : (fun u v => (coordinate u v).1) = coordinates entries := by
    funext u v
    exact (StoredThresholdCoordinates.coordinate_spec entries u v dimension fits).1
  have flagFee (u v : Fin n) : (flag u v).2 ≤ StoredThresholdCoordinates.flagBudget n width :=
    (StoredThresholdCoordinates.flag_spec entries u v dimension fits).2
  have coordinateFee (u v : Fin n) : (coordinate u v).2 ≤ StoredThresholdCoordinates.coordinateBudget n width :=
    (StoredThresholdCoordinates.coordinate_spec entries u v dimension fits).2
  have swapFlag : (fun u v => ((swap flag) u v).1) = swap (flags entries) := by
    funext u v
    exact congrFun (congrFun flagExact v) u
  have swapCoordinate : (fun u v => ((swap coordinate) u v).1) = swap (coordinates entries) := by
    funext u v
    exact congrFun (congrFun coordinateExact v) u
  obtain ⟨front,frontFee⟩ := MeasuredThresholdSignatures.prepareCharged_refines flag flagFee
  obtain ⟨back,backFee⟩ := MeasuredThresholdSignatures.prepareCharged_refines (swap flag) (fun u v => flagFee v u)
  rw [flagExact] at front frontFee
  rw [swapFlag] at back backFee
  let p := MeasuredThresholdSignatures.prepare (flags entries)
  let q := MeasuredThresholdSignatures.prepare (swap (flags entries))
  have capP : p.1.2.length ≤ n := MeasuredThresholdSignatures.groupCount_le (flags entries)
  have capQ : q.1.2.length ≤ n := MeasuredThresholdSignatures.groupCount_le (swap (flags entries))
  have frontBound := Nat.mul_le_mul_right (n*(n*StoredThresholdCoordinates.coordinateBudget n width)) capP
  have backBound := Nat.mul_le_mul_right (n*(n*StoredThresholdCoordinates.coordinateBudget n width)) capQ
  have original := MeasuredGroupedBandFamily.familyRowsFromGroupsCharged_refines A period periodValue periodEq positive
    p.1 coordinate coordinateFee
  have reversed := MeasuredGroupedBandFamily.familyRowsFromGroupsCharged_refines (transpose A) period periodValue periodEq
    positive q.1 (swap coordinate) (fun u v => coordinateFee v u)
  dsimp only at original reversed
  rw [coordinateExact] at original
  rw [swapCoordinate] at reversed
  dsimp only [flag,coordinate,p,q,stored] at front back frontFee backFee original reversed frontBound backBound
  unfold familyRowsWithStoredEntries familyRowsWithRetainedGroups
  dsimp only
  rw [front,back]
  by_cases prefer : (compareGroupCounts p.1.2.length q.1.2.length).1 = true
  · dsimp only [p,q] at prefer
    simp only [ite_eq_left prefer,original.1,true_and,storedEntryOverhead]
    omega
  · dsimp only [p,q] at prefer
    simp only [ite_eq_right prefer,reversed.1,true_and,storedEntryOverhead]
    omega

theorem storedEntryOverhead_mono {n m width bound : Nat} (size : n ≤ m) (widths : width ≤ bound) :
    storedEntryOverhead n width ≤ storedEntryOverhead m bound := by
  have setup := StoredThresholdCoordinates.prepareBudget_mono size widths
  have flagsPaid := StoredThresholdCoordinates.flagBudget_mono size widths
  have coordinatesPaid := StoredThresholdCoordinates.coordinateBudget_mono size widths
  unfold storedEntryOverhead
  gcongr

def family {n : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) : List (Finset (Fin n × Fin n)) × Nat :=
  let rows := familyRows A period periodValue periodEq positive entries
  (rows.1.map GroupedCutRows.edges,rows.2)

theorem family_value (A : Adjacency n) (w : Weights n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (correctPeriod : value period = RationalComputedPotential.period w) :
    (family A period periodValue periodEq positive (build A w period).1).1 =
      TwoSidedGroupedDistanceCover.family A w := by
  unfold family familyRows
  dsimp only
  rw [selectForward_value,groupCount_measured,flags_reverse,groupCount_measured]
  let front := DistancePotentialCover.Grouped.groupCount A w
  let back := DistancePotentialCover.Grouped.groupCount (transpose A) (reverseWeights w)
  change ((if decide (front ≤ back) then _ else _) : List (GroupedCutRows n) × Nat).1.map
    GroupedCutRows.edges = if front ≤ back then _ else _
  by_cases prefer : front ≤ back
  · simp only [prefer,decide_true,ite_true,MeasuredGroupedBandFamily.familyRows_project]
    rw [MeasuredGroupedBandFamily.family_value]
    exact DistancePotentialCover.Grouped.family_fromEntries A w period correctPeriod
  · simp only [prefer,decide_false,Bool.false_eq_true,ite_false]
    rw [coordinates_reverse,List.map_map]
    change (MeasuredGroupedBandFamily.familyRows (transpose A) period periodValue periodEq positive
      (flags (build (transpose A) (reverseWeights w) period).1)
      (coordinates (build (transpose A) (reverseWeights w) period).1)).1.map
      (restore ∘ GroupedCutRows.edges) = _
    rw [← List.map_map,MeasuredGroupedBandFamily.familyRows_project,MeasuredGroupedBandFamily.family_value]
    apply congrArg (List.map (restore (n:=n)))
    apply DistancePotentialCover.Grouped.family_fromEntries
    exact correctPeriod.trans (period_reverse w).symm

private theorem restoreList_paid (cuts : List (Finset (Fin n × Fin n))) :
    (cuts.map (restoreWork n)).sum ≤ cuts.length*(4*n*n+3) := by
  induction cuts with
  | nil => simp
  | cons cut tail ih =>
    have size : cut.card ≤ n*n := (Finset.card_le_univ cut).trans_eq (by simp)
    have cap : restoreWork n cut ≤ 4*n*n+3 := by
      unfold restoreWork
      simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_left 4 size) 3
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem grouped_horizon (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat) :
    (MeasuredGroupedBandFamily.family A period periodValue periodEq positive flag coords).1.length ≤
      2*(n*n+1) := by
  unfold MeasuredGroupedBandFamily.family
  dsimp only
  rw [MeasuredGroupedBandFamily.familyRows,MeasuredGroupedBandFamily.familyRowsFromGroups,MeasuredClippedBandCut.familyRows_project,
    MeasuredClippedBandCut.family_value]
  apply (MultiplePotentialBands.horizon A _ positive).2.trans
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.mul_le_mul_right n (MeasuredThresholdSignatures.groupCount_le flag)) 1)

def budget (n width : Nat) : Nat :=
  orientationBudget n+MeasuredGroupedBandFamily.budget n n width+transposeWork n+
    2*(n*n+1)*(4*n*n+3)+4

theorem budget_mono {n m width limit : Nat} (vertices : n ≤ m) (fits : width ≤ limit) :
    budget n width ≤ budget m limit := by
  have partition := MeasuredThresholdSignatures.prepareBudget_mono vertices
  have grouped := MeasuredGroupedBandFamily.budget_mono vertices vertices fits
  unfold budget orientationBudget transposeWork
  gcongr

theorem family_paid {width : Nat} (A : Adjacency n) (period : Bits) (periodValue : Nat)
    (periodEq : periodValue = value period) (positive : 0 < value period)
    (entries : Vector (Vector Entry n) n) (periodFit : period.length ≤ width)
    (coordFit : ∀ s t, (((entries.get s).get t).2).size ≤ width) :
    (family A period periodValue periodEq positive entries).2 ≤ budget n width := by
  have compare := selectForward_paid (flags entries)
  unfold family familyRows
  dsimp only
  split
  · have cutWork := (MeasuredGroupedBandFamily.family_paid A period periodValue periodEq positive
      (flags entries) (coordinates entries) periodFit coordFit).trans
        (MeasuredGroupedBandFamily.budget_mono le_rfl (MeasuredThresholdSignatures.groupCount_le _) le_rfl)
    change (MeasuredGroupedBandFamily.familyRows A period periodValue periodEq positive
      (flags entries) (coordinates entries)).2 ≤ _ at cutWork
    unfold budget
    omega
  · let back := MeasuredGroupedBandFamily.family (transpose A) period periodValue periodEq positive
      (swap (flags entries)) (swap (coordinates entries))
    let rows := MeasuredGroupedBandFamily.familyRows (transpose A) period periodValue periodEq positive
      (swap (flags entries)) (swap (coordinates entries))
    have cutWork : back.2 ≤ MeasuredGroupedBandFamily.budget n n width :=
      (MeasuredGroupedBandFamily.family_paid (transpose A) period periodValue periodEq positive
        (swap (flags entries)) (swap (coordinates entries)) periodFit (fun s t => coordFit t s)).trans
        (MeasuredGroupedBandFamily.budget_mono le_rfl (MeasuredThresholdSignatures.groupCount_le _) le_rfl)
    have short : back.1.length ≤ 2*(n*n+1) := grouped_horizon _ _ _ _ positive _ _
    have restored := (restoreList_paid back.1).trans (Nat.mul_le_mul_right (4*n*n+3) short)
    have restoreEq : (rows.1.map fun row => 4*row.arcs.length+3).sum = (back.1.map (restoreWork n)).sum := by
      change (rows.1.map (restoreWork n ∘ GroupedCutRows.edges)).sum = _
      rw [← List.map_map]
      rfl
    change (selectForward (flags entries)).2+transposeWork n+back.2+
      (rows.1.map fun row => 4*row.arcs.length+3).sum+4 ≤ _
    rw [restoreEq]
    unfold budget
    omega

end DirectedFlowCutGap.SharedMeasuredOrientation
