import DirectedFlowCutGap.ShortUniformConstrainedMarginal
import DirectedFlowCutGap.RationalShortUniformSearch
import DirectedFlowCutGap.RationalDirectInstanceFactor
import DirectedFlowCutGap.UniformInventorySignatures
import DirectedFlowCutGap.MeasuredInventoryStates

/-! Search a short uniform family at twice the exact instance rounding factor. -/
namespace DirectedFlowCutGap.RationalInstanceConstrainedUniform

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge candidates mem_candidates)
open RationalShortUniformSearch (eligible eligible_value searchInventoryWithin searchInventoryWithin_of_witness)
open ShortUniformConstrainedMarginal (constrainedArcsAt edge_uniform_at_constrained_arc_count)

def constraints {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) : Finset (Edge n) :=
  (eligible A w).filter fun e => 2*(factor : ℚ≥0)*originalWeight A w e < 1

theorem constraints_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    constraints A w factor = constrainedArcsAt (graph A) (weights w) (factor : ℝ) := by
  classical
  ext e
  rw [constraints,constrainedArcsAt]
  simp only [Finset.mem_filter,eligible_value]
  apply and_congr_right
  intro present
  have actual := (Finset.mem_filter.mp present).1
  have weight := (originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual))
  have quiet : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
    congrArg (fun x : ℝ≥0 => (x : ℝ)) weight
  have cast := (NNRat.cast_lt (K := ℝ) :
    ((2*(factor : ℚ≥0)*originalWeight A w e : ℚ≥0) : ℝ) < ((1 : ℚ≥0) : ℝ) ↔
      2*(factor : ℚ≥0)*originalWeight A w e < 1)
  simpa only [NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_ofNat,NNRat.cast_one,quiet] using cast.symm

private def inventory {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  candidates A (RationalEdgeThresholds.demands A w) (Finset.univ \ eligible A w)

private theorem inventory_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    X ∈ inventory A w ↔ Good A w X ∧ X ⊆ eligible A w := by
  rw [inventory,mem_candidates,Good]
  simp only [and_assoc]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rfl

/-- Restrict tuple enumeration to inclusion-minimal original-demand cuts on eligible arcs. -/
def minimalInventory {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  RationalInstanceEdgeFactor.minimalCuts (inventory A w)

private theorem minimalize {n : Nat} (A : Adjacency n) (w : Weights n) (cap : Edge n → ℝ)
    (R : List (Finset (Edge n)))
    (good : ∀ X ∈ R, Good A w X ∧ X ⊆ eligible A w)
    (law : ∀ e, (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤
      cap e) :
    ∃ L : List (Finset (Edge n)), L.length = R.length ∧ (∀ X ∈ L, X ∈ minimalInventory A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        cap e := by
  classical
  have listed (X : Finset (Edge n)) (member : X ∈ R) : X ∈ inventory A w :=
    (inventory_iff A w X).mpr (good X member)
  let shrink (X : Finset (Edge n)) : Finset (Edge n) :=
    if h : X ∈ inventory A w then
      (RationalInstanceEdgeFactor.exists_minimal_subset (inventory A w) X h).choose
    else ∅
  have shrinkSpec (X : Finset (Edge n)) (member : X ∈ R) :
      shrink X ∈ minimalInventory A w ∧ shrink X ⊆ X := by
    simpa only [shrink,dite_eq_left (listed X member),minimalInventory] using
      (RationalInstanceEdgeFactor.exists_minimal_subset (inventory A w) X (listed X member)).choose_spec
  let minimized := R.map shrink
  have length : minimized.length = R.length := by simp [minimized]
  have belongs (X : Finset (Edge n)) (present : X ∈ minimized) : X ∈ minimalInventory A w := by
    obtain ⟨Y,member,rfl⟩ := List.mem_map.mp present
    exact (shrinkSpec Y member).1
  have margin (e : Edge n) : (minimized.countP (fun X => decide (e ∈ X)) : ℝ)/(minimized.length : ℝ) ≤
      cap e := by
    have counts : minimized.countP (fun X => decide (e ∈ X)) ≤ R.countP (fun X => decide (e ∈ X)) := by
      change (R.map shrink).countP (fun X => decide (e ∈ X)) ≤ _
      rw [List.countP_map]
      apply List.countP_mono_left
      intro X member selected
      exact decide_eq_true ((shrinkSpec X member).2 (of_decide_eq_true selected))
    rw [length]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr counts) (by positivity)).trans (law e)
  exact ⟨minimized,length,belongs,margin⟩

def searchAt {n : Nat} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  let pending := constraints A w factor
  if pending = ∅ then some [eligible A w] else searchInventoryWithin A w (minimalInventory A w) (pending.card+1)

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  searchAt A w (RationalDirectInstanceFactor.evaluate A w)

theorem searchAt_spec {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℕ)
    (factor : HasEdgeRoundingFactor (graph A) (weights w) (α : ℝ)) :
    ∃ L, searchAt A w α = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨R,positive,short,valid,law⟩ := edge_uniform_at_constrained_arc_count (graph A) (weights w)
    (α : ℝ) factor
  have bound : R.length ≤ (constraints A w α).card+1 := by
    rwa [constraints_eq A w α]
  have good (X : Finset (Edge n)) (member : X ∈ R) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨canUse,meets⟩ := valid X member
    refine ⟨⟨canUse.trans (Finset.filter_subset _ _),?_⟩,(eligible_value A w).symm ▸ canUse⟩
    exact fun s t requested => meets s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp requested)
  by_cases allPaid : constraints A w α = ∅
  · have actual : eligible A w ⊆ graphEdges (graph A) := by
      rw [eligible_value]
      exact Finset.filter_subset _ _
    obtain ⟨X,member⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨hits,subset⟩ := good X member
    have every : Good A w (eligible A w) := ⟨actual,fun s t demand => edgeCutsPair_mono subset (hits.2 s t demand)⟩
    refine ⟨[eligible A w],by simp [searchAt,allPaid],by simp,by simp [allPaid],?_,?_⟩
    · intro Y present
      rw [List.mem_singleton.mp present]
      exact ⟨every,Finset.Subset.refl _⟩
    · intro e
      by_cases picked : e ∈ eligible A w
      · have paid : 1 ≤ 2*(α : ℚ≥0)*originalWeight A w e := by
          apply le_of_not_gt
          intro against
          have impossible : e ∈ constraints A w α := Finset.mem_filter.mpr ⟨picked,against⟩
          rw [allPaid] at impossible
          exact Finset.notMem_empty _ impossible
        have paidReal := (NNRat.cast_le (K := ℝ)).mpr paid
        simp only [NNRat.cast_one,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast] at paidReal
        simpa only [List.countP_singleton,decide_eq_true picked,ite_true,List.length_cons,List.length_nil,
          Nat.zero_add,Nat.cast_one,div_one] using paidReal
      · simp only [List.countP_singleton,decide_eq_false picked,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div]
        positivity
  · obtain ⟨minimized,length,belongs,margin⟩ := minimalize A w (fun e => 2*(α : ℝ)*(weights w e : ℝ)) R good law
    have usable (X : Finset (Edge n)) (present : X ∈ minimalInventory A w) :
        Good A w X ∧ X ⊆ eligible A w :=
      (inventory_iff A w X).mp (RationalInstanceEdgeFactor.minimalCuts_subset _ present)
    obtain ⟨L,found,rest⟩ := searchInventoryWithin_of_witness (a := α) A w (minimalInventory A w)
      minimized (length.symm ▸ positive) (length.symm ▸ bound) usable belongs (fun e _ => margin e)
    exact ⟨L,by simpa [searchAt,allPaid] using found,rest⟩

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := RationalInstanceEdgeFactor.least A w
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [search,RationalDirectInstanceFactor.evaluate_eq] using
    searchAt_spec A w (RationalInstanceEdgeFactor.least A w) (RationalInstanceEdgeFactor.least_valid A w)

/-- The original total-weight factor is a valid supplied factor for the same search. -/
theorem searchAt_original_factor_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, searchAt A w α = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) :=
  searchAt_spec A w _ (ExactFlowCutGap.efg_bound n _ (graph A) (weights w) rfl)

private def coordinates {n : Nat} (pending : Finset (Edge n)) : List (Edge n) :=
  (RetainedTapeInput.allPairs n).filter fun e => decide (e ∈ pending)

private theorem coordinates_iff {n : Nat} (pending : Finset (Edge n)) (e : Edge n) :
    e ∈ coordinates pending ↔ e ∈ pending := by
  simp [coordinates,RetainedTapeInput.mem_allPairs]

private theorem coordinates_length {n : Nat} (pending : Finset (Edge n)) :
    (coordinates pending).length = pending.card := by
  have set_eq : (coordinates pending).toFinset = pending := by
    ext e
    exact List.mem_toFinset.trans (coordinates_iff pending e)
  have distinct := (RetainedTapeInput.allPairs_nodup n).filter (fun e => decide (e ∈ pending))
  exact (List.toFinset_card_of_nodup distinct).symm.trans (congrArg Finset.card set_eq)

private def present {n : Nat} (axis : List (Edge n)) (X : Finset (Edge n)) (i : Fin axis.length) : Bool :=
  decide (axis.get i ∈ X)

private def withinCaps {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (axis : List (Edge n)) (L : List (Finset (Edge n))) : Bool :=
  axis.all fun e => decide ((L.countP (fun X => decide (e ∈ X)) : ℚ≥0)/(L.length : ℚ≥0) ≤
    2*(factor : ℚ≥0)*originalWeight A w e)

private theorem withinCaps_iff {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (axis : List (Edge n)) (L : List (Finset (Edge n))) :
    withinCaps A w factor axis L = true ↔
      ∀ e ∈ axis, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  simp only [withinCaps,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro _
  simpa only [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_ofNat] using
    (NNRat.cast_le (K := ℝ) (p := (L.countP (fun X => decide (e ∈ X)) : ℚ≥0)/(L.length : ℚ≥0))
      (q := 2*(factor : ℚ≥0)*originalWeight A w e)).symm

private abbrev StateBuilder (n : Nat) :=
  List (Edge n) → List (Finset (Edge n)) → Nat → List (List (Finset (Edge n)))

private def searchAtUsing {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (build : StateBuilder n) : Option (List (Finset (Edge n))) :=
  let pending := constraints A w factor
  if pending = ∅ then some [eligible A w] else
    let axis := coordinates pending
    let choices := minimalInventory A w
    (List.range (pending.card+1)).findSome? fun t =>
      (build axis choices (t+1)).find? (withinCaps A w factor axis)

/-- Search at increasing horizons using one representative for each constraining count vector. -/
def searchAtByCounts {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    Option (List (Finset (Edge n))) :=
  searchAtUsing A w factor (fun axis => UniformInventorySignatures.states (present axis))

private def extensionsAt {n : Nat} (A : Adjacency n) (w : Weights n) (factor T : Nat) : Nat :=
  UniformInventorySignatures.extensionCount (present (coordinates (constraints A w factor)))
    (minimalInventory A w) T

private theorem extensionsAt_le {n : Nat} (A : Adjacency n) (w : Weights n) (factor T : Nat) :
    extensionsAt A w factor T ≤ T*(minimalInventory A w).length*T^(constraints A w factor).card := by
  rw [← coordinates_length (constraints A w factor)]
  exact UniformInventorySignatures.extensionCount_le _ _ _

/-- Count the candidate extensions if every positive search horizon is tried.
This counts the repeated state construction from zero for each horizon. -/
def countedExtensionEnvelope {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) : Nat :=
  ∑ s ∈ Finset.range ((constraints A w factor).card+1), extensionsAt A w factor (s+1)

theorem countedExtensionEnvelope_le {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    let c := (constraints A w factor).card
    countedExtensionEnvelope A w factor ≤ (c+1)*((c+1)*(minimalInventory A w).length*(c+1)^c) := by
  let c := (constraints A w factor).card
  let q := (minimalInventory A w).length
  change (∑ s ∈ Finset.range (c+1), extensionsAt A w factor (s+1)) ≤ (c+1)*((c+1)*q*(c+1)^c)
  have each (s : Nat) (member : s ∈ Finset.range (c+1)) :
      extensionsAt A w factor (s+1) ≤ (c+1)*q*(c+1)^c := by
    have smaller : s+1 ≤ c+1 := Finset.mem_range.mp member
    exact (extensionsAt_le A w factor (s+1)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right q smaller) (Nat.pow_le_pow_left smaller c))
  exact (Finset.sum_le_sum each).trans_eq (by simp)

private theorem searchAtUsing_spec {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (build : StateBuilder n)
    (validState : ∀ axis choices t L, L ∈ build axis choices t →
      L.length = t ∧ ∀ cut ∈ L, cut ∈ choices)
    (represent : ∀ axis choices t (L : List (Finset (Edge n))), L.length = t →
      (∀ cut ∈ L, cut ∈ choices) → ∃ S ∈ build axis choices t,
        UniformInventorySignatures.signature (present axis) S =
          UniformInventorySignatures.signature (present axis) L)
    (valid : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ L, searchAtUsing A w factor build = some L ∧
      0 < L.length ∧ L.length ≤ (constraints A w factor).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨R,reference,positive,bounded,good,law⟩ := searchAt_spec A w factor valid
  by_cases allPaid : constraints A w factor = ∅
  · refine ⟨R,?_,positive,bounded,good,law⟩
    simpa only [searchAtUsing,searchAt,ite_eq_left allPaid] using reference
  · let axis := coordinates (constraints A w factor)
    let choices := minimalInventory A w
    obtain ⟨M,length,available,cap⟩ := minimalize A w
      (fun e => 2*(factor : ℝ)*(originalWeight A w e : ℝ)) R good law
    let t := M.length-1
    have fit : M.length = t+1 := by
      dsimp only [t]
      omega
    have inRange : t ∈ List.range ((constraints A w factor).card+1) := by
      apply List.mem_range.mpr
      omega
    obtain ⟨S,member,same⟩ := represent axis choices (t+1) M fit available
    have slen := (validState axis choices _ _ member).1
    have passes : withinCaps A w factor axis S = true := by
      apply (withinCaps_iff A w factor axis S).mpr
      intro e coordinate
      obtain ⟨i,read⟩ := List.mem_iff_get.mp coordinate
      have sameCount : S.countP (fun X => decide (e ∈ X)) = M.countP (fun X => decide (e ∈ X)) := by
        have value := congrArg (fun v : Vector Nat axis.length => v[i.val]) same
        simpa only [UniformInventorySignatures.signature,Vector.getElem_ofFn,present,read] using value
      rw [sameCount,slen,← fit]
      exact cap e
    let visit (s : Nat) := (build axis choices (s+1)).find?
      (withinCaps A w factor axis)
    have hasCandidate : (visit t).isSome := by
      change ((build axis choices (t+1)).find?
        (withinCaps A w factor axis)).isSome = true
      rw [List.isSome_find?,List.any_eq_true]
      exact ⟨S,member,passes⟩
    have nonempty : ((List.range ((constraints A w factor).card+1)).findSome? visit).isSome := by
      rw [List.isSome_findSome?,List.any_eq_true]
      exact ⟨t,inRange,hasCandidate⟩
    obtain ⟨L,result⟩ := Option.isSome_iff_exists.mp nonempty
    obtain ⟨steps,timeInRange,selected⟩ := List.exists_of_findSome?_eq_some result
    have selectedState := validState axis choices _ _
      (List.mem_of_find?_eq_some selected)
    have len_pos : 0 < L.length := by rw [selectedState.1]; omega
    have horizon : L.length ≤ (constraints A w factor).card+1 := by
      rw [selectedState.1]
      exact List.mem_range.mp timeInRange
    have usable (X : Finset (Edge n)) (used : X ∈ L) : Good A w X ∧ X ⊆ eligible A w :=
      (inventory_iff A w X).mp (RationalInstanceEdgeFactor.minimalCuts_subset _ (selectedState.2 X used))
    refine ⟨L,by simpa only [searchAtUsing,ite_eq_right allPaid] using result,len_pos,horizon,usable,?_⟩
    intro e
    by_cases onAxis : e ∈ axis
    · exact (withinCaps_iff A w factor axis L).mp (List.find?_some selected) e onAxis
    · by_cases picked : e ∈ eligible A w
      · have paid : 1 ≤ 2*(factor : ℚ≥0)*originalWeight A w e := le_of_not_gt fun lt =>
          onAxis ((coordinates_iff _ _).mpr (Finset.mem_filter.mpr ⟨picked,lt⟩))
        have paidReal := (NNRat.cast_le (K := ℝ)).mpr paid
        simp only [NNRat.cast_one,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast] at paidReal
        exact (div_le_one₀ (Nat.cast_pos.mpr len_pos)).mpr (Nat.cast_le.mpr List.countP_le_length) |>.trans paidReal
      · have zero : L.countP (fun C => decide (e ∈ C)) = 0 :=
          List.countP_eq_zero.mpr (fun C member hit => picked ((usable C member).2 (of_decide_eq_true hit)))
        rw [zero,Nat.cast_zero,zero_div]
        positivity

theorem searchAtByCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (valid : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ L, searchAtByCounts A w factor = some L ∧
      0 < L.length ∧ L.length ≤ (constraints A w factor).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  exact searchAtUsing_spec A w factor (fun axis => UniformInventorySignatures.states (present axis))
    (fun axis choices t _ => UniformInventorySignatures.states_sound (present axis) choices t)
    (fun axis choices _ _ => UniformInventorySignatures.states_cover (present axis) choices) valid

private def firstWithFee {S C : Type} (act : S → Option C × Nat) : List S → Option C × Nat
  | [] => (none,0)
  | s :: tail =>
    let step := act s
    match step.1 with
    | some value => (some value,step.2)
    | none =>
      let rest := firstWithFee act tail
      (rest.1,step.2+rest.2)

private theorem firstWithFee_spec {S C : Type} (act : S → Option C × Nat) (budget : S → Nat)
    (bounded : ∀ s, (act s).2 ≤ budget s) (items : List S) :
    (firstWithFee act items).1 = items.findSome? (fun s => (act s).1) ∧
      (firstWithFee act items).2 ≤ (items.map budget).sum := by
  induction items with
  | nil => simp [firstWithFee]
  | cons s tail ih =>
    cases h : (act s).1 with
    | none =>
      simpa only [firstWithFee,h,List.findSome?,List.map_cons,List.sum_cons] using
        And.intro ih.1 (Nat.add_le_add (bounded s) ih.2)
    | some val =>
      simpa only [firstWithFee,h,List.findSome?,List.map_cons,List.sum_cons] using
        And.intro (Eq.refl (some val)) ((bounded s).trans (Nat.le_add_right (budget s) _))

private def visitWithFee {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (axis : List (Edge n)) (choices : List (Finset (Edge n))) (T : Nat) :
    Option (List (Finset (Edge n))) × Nat :=
  let reached := MeasuredInventoryStates.states (present axis) choices T
  (reached.1.find? (withinCaps A w factor axis),reached.2)

/-- Record binary key construction and comparisons in the reached count states. -/
def searchAtRecorded {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    Option (List (Finset (Edge n))) × Nat :=
  let pending := constraints A w factor
  if pending = ∅ then (some [eligible A w],0) else
    let axis := coordinates pending
    let choices := minimalInventory A w
    firstWithFee (fun t => visitWithFee A w factor axis choices (t+1)) (List.range (pending.card+1))

private def countStateBudget (c q T : Nat) : Nat :=
  T*MeasuredInventoryStates.roundBudget c (q*T^c) T

/-- Upper bound the recorded key work across every horizon the search may reach. -/
theorem searchAtRecorded_steps_le {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    let c := (constraints A w factor).card
    let q := (minimalInventory A w).length
    (searchAtRecorded A w factor).2 ≤ ((List.range (c+1)).map (fun t => countStateBudget c q (t+1))).sum := by
  let c := (constraints A w factor).card
  let choices := minimalInventory A w
  let axis := coordinates (constraints A w factor)
  by_cases allPaid : constraints A w factor = ∅
  · simp only [searchAtRecorded,ite_eq_left allPaid,Nat.zero_le]
  · have bounded (t : Nat) : (visitWithFee A w factor axis choices (t+1)).2 ≤
        countStateBudget c choices.length (t+1) := by
      have h := MeasuredInventoryStates.states_steps_le (present axis) choices (t+1)
      simpa only [visitWithFee,countStateBudget,axis,coordinates_length,c] using h
    exact (show (searchAtRecorded A w factor).2 ≤ _ from by
      simp only [searchAtRecorded,ite_eq_right allPaid]
      exact (firstWithFee_spec _ _ bounded (List.range (c+1))).2)

theorem searchAtRecorded_spec {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (valid : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ L, (searchAtRecorded A w factor).1 = some L ∧
      0 < L.length ∧ L.length ≤ (constraints A w factor).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  let build : StateBuilder n := fun axis choices t =>
    (MeasuredInventoryStates.states (present axis) choices t).1
  have output : (searchAtRecorded A w factor).1 = searchAtUsing A w factor build := by
    by_cases allPaid : constraints A w factor = ∅
    · simp only [searchAtRecorded,searchAtUsing,ite_eq_left allPaid]
    · simp only [searchAtRecorded,searchAtUsing,ite_eq_right allPaid]
      exact (firstWithFee_spec _ (fun t => (visitWithFee A w factor
        (coordinates (constraints A w factor)) (minimalInventory A w) (t+1)).2)
        (fun _ => le_rfl) _).1
  rw [output]
  exact searchAtUsing_spec A w factor build
    (fun axis choices t => (MeasuredInventoryStates.states_spec (present axis) choices t).1)
    (fun axis choices t => (MeasuredInventoryStates.states_spec (present axis) choices t).2.1) valid

end DirectedFlowCutGap.RationalInstanceConstrainedUniform
