import DirectedFlowCutGap.CachedDistanceTable
import DirectedFlowCutGap.MeasuredDistanceCoordinates
import DirectedFlowCutGap.MeasuredCompatiblePlacement
import DirectedFlowCutGap.MultiplePotentialBands
import DirectedFlowCutGap.AlignedPotentialBandFamily
import DirectedFlowCutGap.RationalCheckedCorridorFamily
import Mathlib.Algebra.Order.Floor.Div
import DirectedFlowCutGap.RationalSparsestEdgeDistances
import DirectedFlowCutGap.RationalComputedPotential
import Mathlib.Data.NNRat.Floor

/-! Short families from the actual sources of reachable threshold demands.
Clipped shortest distances are automatic common-period potentials. -/
namespace DirectedFlowCutGap.DistancePotentialCover

open scoped BigOperators NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalSparsestEdgeDistances (distance observe distance_exact)
open RationalComputedPotential (period period_positive scaled scaled_value)
variable {n : Nat}

abbrev DistanceTable (n : Nat) := Vector (Vector (Option ℚ≥0) n) n

private def table (A : Adjacency n) (w : Weights n) : DistanceTable n :=
  let targets := CachedDistanceTable.table A w
  Vector.ofFn fun s => Vector.ofFn fun v => (targets.get v).get s

private theorem table_cell (A : Adjacency n) (w : Weights n) (s v : Fin n) :
    (table A w)[s.val][v.val] = distance A w (s,v) := by
  simpa only [table,Vector.getElem_ofFn,Fin.eta] using CachedDistanceTable.table_value A w s v

private def conditionalClip (d : Option ℚ≥0) : ℚ≥0 := min 1 (d.getD 1)

private theorem clip_observe (d : Option ℚ≥0) :
    (((conditionalClip d : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = min 1 (observe d) := by
  cases d with
  | none => simp [conditionalClip,observe]
  | some d =>
    have eq : ((1 : ℚ≥0) : ℝ≥0) = 1 := NNRat.cast_one
    change (((min 1 d : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = min 1 ((d : ℝ≥0) : ℝ≥0∞)
    by_cases ge : 1 ≤ d
    · rw [min_eq_left ge,eq,ENNReal.coe_one,min_eq_left]
      norm_cast
    · have le : d ≤ 1 := le_of_not_ge ge
      rw [min_eq_right le,min_eq_right]
      norm_cast

private def coordinate (D : DistanceTable n) (H : Nat) (s v : Fin n) : Nat :=
  ⌊(H : ℚ≥0)*conditionalClip D[s.val][v.val]⌋₊

private theorem coordinate_clip (A : Adjacency n) (w : Weights n) (H : Nat) (s v : Fin n) :
    coordinate (table A w) H s v = ⌊(H : ℝ)*(min 1 (edgeDistance (graph A) (weights w) s v)).toReal⌋₊ := by
  have clip := clip_observe (distance A w (s,v))
  rw [distance_exact] at clip
  have real := congrArg ENNReal.toReal clip
  change (conditionalClip (distance A w (s,v)) : ℝ) = _ at real
  simp only [coordinate,table_cell]
  rw [← real, ← NNRat.floor_cast (K:=ℝ) ((H : ℚ≥0)*conditionalClip (distance A w (s,v)))]
  simp only [NNRat.cast_mul,NNRat.cast_natCast]

private theorem arc_step {A : Adjacency n} {w : Weights n} (s : Fin n) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    coordinate (table A w) (period w) s e.2-coordinate (table A w) (period w) s e.1 ≤ scaled w e := by
  let G := graph A
  let d := fun v => edgeDistance G (weights w) s v
  let clip := fun v => min 1 (d v)
  have step : d e.2 ≤ d e.1+(weights w e : ℝ≥0∞) :=
    (edgeDistance_triangle G (weights w) s e.1 e.2).trans
      (add_le_add_right (edgeDistance_le_of_adj (weights w) ((mem_graphEdges G e).mp actual)) _)
  have clipped : clip e.2 ≤ clip e.1+(weights w e : ℝ≥0∞) := by
    by_cases full : 1 ≤ d e.1
    · exact (min_le_left _ _).trans (by simp [clip,min_eq_left full])
    · unfold clip
      rw [min_eq_right (le_of_not_ge full)]
      exact (min_le_right _ _).trans step
  have finite : clip e.1 ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (min_le_left _ _)
  have seen := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite,ENNReal.coe_ne_top⟩) clipped
  rw [ENNReal.toReal_add finite ENNReal.coe_ne_top,ENNReal.coe_toReal] at seen
  have more := mul_le_mul_of_nonneg_left seen (show (0 : ℝ) ≤ period w from Nat.cast_nonneg _)
  have exactStep : (scaled w e : ℝ) = (period w : ℝ)*weights w e := by
    exact_mod_cast scaled_value w e
  rw [mul_add,← exactStep] at more
  have rounded := Nat.floor_mono more
  rw [Nat.floor_add_natCast (by positivity)] at rounded
  rw [coordinate_clip,coordinate_clip]
  exact Nat.sub_le_iff_le_add.mpr (rounded.trans_eq (Nat.add_comm _ _))

private theorem separates {A : Adjacency n} {w : Weights n} {s v : Fin n}
    (demand : (s,v) ∈ edgeThresholdDemands (graph A) (weights w)) :
    coordinate (table A w) (period w) s s+period w ≤ coordinate (table A w) (period w) s v := by
  rw [coordinate_clip,coordinate_clip]
  change 1 ≤ edgeDistance (graph A) (weights w) s v at demand
  simp [edgeDistance_self,min_eq_left demand]

private def sources (D : DistanceTable n) : List (Fin n) :=
  (List.finRange n).filter fun s =>
    (List.finRange n).any fun t => (D[s.val][t.val]).elim false (fun d => decide (1 ≤ d))

private theorem reachable_source {A : Adjacency n} {w : Weights n} {s t : Fin n}
    (demand : (s,t) ∈ edgeThresholdDemands (graph A) (weights w))
    (reachable : Nonempty (SimplePath (graph A) s t)) : s ∈ sources (table A w) := by
  have exact := distance_exact A w (s,t)
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,List.any_eq_true.mpr ⟨t,List.mem_finRange _,?_⟩⟩
  simp only [table_cell]
  cases result : distance A w (s,t) with
  | none =>
    rw [result] at exact
    exact ((edgeDistance_eq_top_iff (graph A) (weights w) s t).mp exact.symm reachable).elim
  | some d =>
    rw [result] at exact
    change 1 ≤ edgeDistance (graph A) (weights w) s t at demand
    rw [← exact] at demand
    change 1 ≤ ((d : ℝ≥0) : ℝ≥0∞) at demand
    have fits : (1 : ℚ≥0) ≤ d := by exact_mod_cast demand
    simp [fits]

private theorem source_reachable {A : Adjacency n} {w : Weights n} {s : Fin n}
    (listed : s ∈ sources (table A w)) :
    ∃ t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧ Nonempty (SimplePath (graph A) s t) := by
  obtain ⟨t,_,hits⟩ := List.any_eq_true.mp (List.mem_filter.mp listed).2
  simp only [table_cell] at hits
  have same := distance_exact A w (s,t)
  cases result : distance A w (s,t) with
  | none => simp [result] at hits
  | some d =>
    rw [result] at same
    have ready : (1 : ℚ≥0) ≤ d := by simpa [result] using hits
    refine ⟨t,?_,?_⟩
    · change (1 : ℝ≥0∞) ≤ edgeDistance (graph A) (weights w) s t
      rw [← same]
      change (1 : ℝ≥0∞) ≤ ((d : ℝ≥0) : ℝ≥0∞)
      exact_mod_cast ready
    · by_contra missing
      have far := (edgeDistance_eq_top_iff (graph A) (weights w) s t).mpr missing
      exact ENNReal.coe_ne_top (same.trans far)

def sourceCount (A : Adjacency n) (w : Weights n) : Nat := (sources (table A w)).length

private def potentials (D : DistanceTable n) (H : Nat) (reached : List (Fin n)) :
    Fin reached.length → Fin n → Nat := fun i v => coordinate D H (reached.get i) v

private theorem covers (A : Adjacency n) (w : Weights n) :
    let P := potentials (table A w) (period w) (sources (table A w))
    ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period w ≤ P j t := by
  intro P s t demand path
  obtain ⟨i,label⟩ := List.mem_iff_get.mp (reachable_source demand path)
  refine ⟨i,?_⟩
  change coordinate (table A w) (period w) ((sources (table A w)).get i) s+period w ≤
    coordinate (table A w) (period w) ((sources (table A w)).get i) t
  rw [label]
  exact separates demand

private theorem increment_sum (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    let P := potentials (table A w) (period w) (sources (table A w))
    (∑ j : Fin (sourceCount A w), (P j e.2-P j e.1)) ≤ sourceCount A w*scaled w e := by
  intro P
  calc
    _ ≤ ∑ _j : Fin (sourceCount A w), scaled w e :=
      Finset.sum_le_sum (fun j _ => arc_step ((sources (table A w)).get j) e actual)
    _ = _ := by simp

theorem sourceCount_zero_iff (A : Adjacency n) (w : Weights n) :
    sourceCount A w = 0 ↔ RationalInstanceEdgeFactor.least A w = 0 := by
  rw [← RationalInstanceEdgeFactor.emptyCutAccepted_zero, RationalInstanceEdgeFactor.emptyCutAccepted_iff]
  constructor
  · intro zero s t demand path
    have listed := reachable_source demand ⟨path⟩
    have nil := List.eq_nil_of_length_eq_zero zero
    rw [nil] at listed
    exact (List.not_mem_nil listed).elim
  · intro empty
    unfold sourceCount
    rw [List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
    intro s found
    obtain ⟨t,demand,⟨path⟩⟩ := source_reachable found
    obtain ⟨e,_,selected⟩ := empty s t demand path
    exact Finset.notMem_empty e selected

/-- A graph with at most one reachable threshold source has exact integer
instance factor given by that count. The coordinates are computed. -/
def exactSingleFactor (A : Adjacency n) (w : Weights n) : Option Nat :=
  let k := sourceCount A w
  if k ≤ 1 then some k else none

theorem exactSingleFactor_value (A : Adjacency n) (w : Weights n) {factor : Nat}
    (returned : exactSingleFactor A w = some factor) : factor = RationalInstanceEdgeFactor.least A w := by
  unfold exactSingleFactor at returned
  dsimp only at returned
  split at returned
  · rename_i small
    obtain rfl := Option.some.inj returned
    have cap (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
        let P := potentials (table A w) (period w) (sources (table A w))
        ((∑ j : Fin (sourceCount A w), (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤ (period w : ℝ≥0)*weights w e := by
      intro P
      have bounded := (increment_sum A w e actual).trans
        (Nat.mul_le_mul_right (scaled w e) small)
      have reduced : ((∑ j : Fin (sourceCount A w), (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤
          (scaled w e : ℝ≥0) := by
        rw [Nat.one_mul] at bounded
        exact_mod_cast bounded
      rwa [scaled_value] at reduced
    have one := MultiplePotentialBands.factor_one A (potentials (table A w) (period w) (sources (table A w)))
      (period_positive w) (weights w) cap (covers A w)
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1 (by simpa only [Nat.cast_one] using one)
    have zero := sourceCount_zero_iff A w
    omega
  · contradiction

def family (A : Adjacency n) (w : Weights n) : List (Finset (Fin n × Fin n)) :=
  let D := table A w
  let reached := sources D
  let H := period w
  MultiplePotentialBands.family A (potentials D H reached) H

set_option maxHeartbeats 800000 in
theorem family_spec (A : Adjacency n) (w : Weights n) :
    0 < (family A w).length ∧ (family A w).length ≤ 2*(sourceCount A w*n+1) ∧
      (∀ X ∈ family A w, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(2*(sourceCount A w : ℝ≥0))*weights w e := by
  let reached := sources (table A w)
  let P := potentials (table A w) (period w) reached
  have positive := period_positive w
  have horizon := MultiplePotentialBands.horizon A P positive
  refine ⟨horizon.1,horizon.2,MultiplePotentialBands.family_cuts A P positive _ (covers A w),?_⟩
  rintro ⟨u,v⟩ actual
  let m := sourceCount A w
  let cap := (m : ℝ≥0)*weights w (u,v)
  have all : (∑ j : Fin reached.length, (P j v-P j u)) ≤ m*scaled w (u,v) :=
    increment_sum A w (u,v) actual
  have bounded : ((∑ j : Fin reached.length, (P j v-P j u) : Nat) : ℝ≥0) ≤ (period w : ℝ≥0)*cap := by
    have cast : ((∑ j : Fin reached.length, (P j v-P j u) : Nat) : ℝ≥0) ≤
        (m : ℝ≥0)*(scaled w (u,v) : ℝ≥0) := by exact_mod_cast all
    rw [scaled_value] at cast
    exact cast.trans_eq (by dsimp [cap]; ring)
  exact (MultiplePotentialBands.family_marginal A P positive u v cap bounded).trans_eq (by
    change _ = ((family A w).length : ℝ≥0)*(2*(m : ℝ≥0))*weights w (u,v)
    dsimp only [cap, family]
    ring)

theorem family_original_factor (A : Adjacency n) (w : Weights n)
    (enough : 2*sourceCount A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  apply ((family_spec A w).2.2.2 e actual).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast enough) bot_le) bot_le

theorem family_single_source (A : Adjacency n) (w : Weights n) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w)) (single : sourceCount A w ≤ 1) :
    (family A w).length ≤ 2*(n+1) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  have short := (family_spec A w).2.1
  have fit : sourceCount A w*n ≤ n := by simpa using Nat.mul_le_mul_right n single
  have factor := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  exact ⟨short.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right fit 1)),
    family_original_factor A w (by omega)⟩

/-- Each potential rounds its own breakpoints to the same vertex-sized index. -/
def alignedFamily (A : Adjacency n) (w : Weights n) : List (Finset (Fin n × Fin n)) :=
  let D := table A w
  let P := potentials D (period w) (sources D)
  AlignedPotentialBandFamily.family A P (period_positive w)

theorem alignedFamily_spec (A : Adjacency n) (w : Weights n) :
    (alignedFamily A w).length = n+1 ∧
      (∀ X ∈ alignedFamily A w, X ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), ((alignedFamily A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(2*(sourceCount A w : ℝ≥0))*weights w e := by
  let reached := sources (table A w)
  let P := potentials (table A w) (period w) reached
  have positive := period_positive w
  refine ⟨AlignedPotentialBandFamily.family_length A P positive,
    AlignedPotentialBandFamily.family_valid A P positive _ (covers A w), ?_⟩
  rintro ⟨u,v⟩ actual
  let m := sourceCount A w
  have all : (∑ j : Fin reached.length, (P j v-P j u)) ≤ m*scaled w (u,v) := increment_sum A w (u,v) actual
  have bounded : ((∑ j : Fin reached.length, (P j v-P j u) : Nat) : ℝ≥0) ≤
      (period w : ℝ≥0)*((m : ℝ≥0)*weights w (u,v)) := by
    have cast : ((∑ j : Fin reached.length, (P j v-P j u) : Nat) : ℝ≥0) ≤
        (m : ℝ≥0)*(scaled w (u,v) : ℝ≥0) := by exact_mod_cast all
    rw [scaled_value] at cast
    exact cast.trans_eq (by ring)
  exact (AlignedPotentialBandFamily.family_marginal A P positive u v _ bounded).trans_eq (by ring)

theorem alignedFamily_at_original_factor (A : Adjacency n) (w : Weights n)
    (fit : sourceCount A w ≤ 8*ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A), ((alignedFamily A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (n+1 : ℕ)*(16*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  intro e actual
  apply ((alignedFamily_spec A w).2.2 e actual).trans
  have rate : 2*(sourceCount A w : ℝ≥0) ≤
      16*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0) := by
    have bound := Nat.mul_le_mul_left 2 fit
    rw [← Nat.mul_assoc] at bound
    exact_mod_cast bound
  gcongr

def guardedAlignedFamily (A : Adjacency n) (w : Weights n) : Option (List (Finset (Fin n × Fin n))) :=
  let W := RationalEdgeDecomposition.originalTotal A w
  if sourceCount A w ≤ 8*RationalCheckedCorridorFamily.lowerFactor n W then some (alignedFamily A w) else none

theorem guardedAlignedFamily_sound (A : Adjacency n) (w : Weights n) {cuts : List (Finset (Fin n × Fin n))}
    (chosen : guardedAlignedFamily A w = some cuts) : cuts.length = n+1 ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(16*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  unfold guardedAlignedFamily at chosen
  dsimp only at chosen
  split at chosen
  · rename_i accepted
    obtain rfl := Option.some.inj chosen
    have lower := RationalCheckedCorridorFamily.lowerFactor_le n (RationalEdgeDecomposition.originalTotal A w)
    rw [RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast] at lower
    exact ⟨(alignedFamily_spec A w).1,(alignedFamily_spec A w).2.1,
      alignedFamily_at_original_factor A w (accepted.trans (Nat.mul_le_mul_left 8 lower))⟩
  · contradiction

private def originalArcQuota (A : Adjacency n) (w : Weights n) : (Fin n × Fin n) → Nat :=
  let lower := RationalCheckedCorridorFamily.lowerFactor n (RationalEdgeDecomposition.originalTotal A w)
  fun e => 4*lower*scaled w e

private theorem originalArcQuota_le (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) :
    (originalArcQuota A w e : ℝ≥0) ≤
      (period w : ℝ≥0)*(4*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e) := by
  have lower := RationalCheckedCorridorFamily.lowerFactor_le n (RationalEdgeDecomposition.originalTotal A w)
  rw [RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast] at lower
  have cast : (RationalCheckedCorridorFamily.lowerFactor n (RationalEdgeDecomposition.originalTotal A w) : ℝ≥0) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0) := by exact_mod_cast lower
  simp only [originalArcQuota, Nat.cast_mul, Nat.cast_ofNat, scaled_value]
  calc
    _ ≤ 4*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*
        ((period w : ℝ≥0)*weights w e) := by gcongr
    _ = _ := by ring

/-- Test the sum of positive increments on each actual arc before materializing any cuts. -/
def edgeCheckedAlignedFamily (A : Adjacency n) (w : Weights n) :
    Option (List (Finset (Fin n × Fin n))) :=
  let D := table A w
  let P := potentials D (period w) (sources D)
  AlignedPotentialBandFamily.checkedFamily A P (period_positive w) (originalArcQuota A w)

theorem edgeCheckedAlignedFamily_sound (A : Adjacency n) (w : Weights n)
    {cuts : List (Finset (Fin n × Fin n))} (chosen : edgeCheckedAlignedFamily A w = some cuts) :
    cuts.length = n+1 ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  let P := potentials (table A w) (period w) (sources (table A w))
  obtain ⟨len, valid, marginal⟩ := AlignedPotentialBandFamily.checkedFamily_sound A P (period_positive w)
    (originalArcQuota A w) _ (fun e _ => originalArcQuota_le A w e) _ (covers A w) chosen
  exact ⟨len,valid,fun e actual => (marginal e actual).trans_eq (by ring)⟩

namespace Grouped

private def targets (D : DistanceTable n) (s : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun t => (D[s.val][t.val]).elim false (fun d => decide (1 ≤ d))

private def groups (D : DistanceTable n) : List (List (Fin n)) :=
  ((sources D).map (targets D)).eraseDups

private def members (D : DistanceTable n) (group : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun s => targets D s == group

private theorem mem_targets {A : Adjacency n} {w : Weights n} {s t : Fin n} :
    t ∈ targets (table A w) s ↔
      (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧ Nonempty (SimplePath (graph A) s t) := by
  have exact := distance_exact A w (s,t)
  rw [targets,List.mem_filter]
  simp only [List.mem_finRange,true_and,table_cell]
  change _ ↔ (1 ≤ edgeDistance (graph A) (weights w) s t) ∧ _
  cases found : distance A w (s,t) with
  | none =>
    rw [found] at exact
    have empty := (edgeDistance_eq_top_iff (graph A) (weights w) s t).mp exact.symm
    simp [empty]
  | some d =>
    rw [found] at exact
    have reached : Nonempty (SimplePath (graph A) s t) := by
      by_contra absent
      have infinite := (edgeDistance_eq_top_iff (graph A) (weights w) s t).mpr absent
      exact ENNReal.coe_ne_top (exact.trans infinite)
    simp only [Option.elim_some,decide_eq_true_eq,reached,and_true,← exact, observe]
    exact_mod_cast (show (1 : ℚ≥0) ≤ d ↔ 1 ≤ d from Iff.rfl)

private def nearest (H : Nat) (row : Fin n → Fin n → Nat) (v : Fin n) : List (Fin n) → Nat
  | [] => H
  | s::ss => min (row s v) (nearest H row v ss)

private theorem nearest_le {H : Nat} {row : Fin n → Fin n → Nat} {v s : Fin n} {group : List (Fin n)}
    (found : s ∈ group) : nearest H row v group ≤ row s v := by
  induction group with
  | nil => simp at found
  | cons x xs ih =>
    rcases List.mem_cons.mp found with equal | later
    · subst x
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih later)

private theorem le_nearest {H : Nat} {row : Fin n → Fin n → Nat} {v : Fin n} {group : List (Fin n)}
    (lower : ∀ s ∈ group, H ≤ row s v) : H ≤ nearest H row v group := by
  induction group with
  | nil => rfl
  | cons x xs ih =>
    exact le_min (lower x (by simp)) (ih fun s found => lower s (by simp [found]))

private theorem nearest_step (H δ : Nat) (row : Fin n → Fin n → Nat) (u v : Fin n)
    (one : ∀ s, row s v ≤ δ+row s u) (group : List (Fin n)) :
    nearest H row v group ≤ δ+nearest H row u group := by
  induction group with
  | nil => exact Nat.le_add_left _ _
  | cons s ss ih =>
    simp only [nearest]
    by_cases earlier : row s u ≤ nearest H row u ss
    · rw [min_eq_left earlier]
      exact (min_le_left _ _).trans (one s)
    · rw [min_eq_right (le_of_not_ge earlier)]
      exact (min_le_right _ _).trans ih

private def groupPotentials (D : DistanceTable n) (H : Nat) : Fin (groups D).length → Fin n → Nat :=
  fun j v => nearest H (coordinate D H) v (members D ((groups D).get j))

private theorem groups_cover (A : Adjacency n) (w : Weights n) :
    let P := groupPotentials (table A w) (period w)
    ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period w ≤ P j t := by
  intro P s t demand reached
  let D := table A w
  let H := period w
  let signature := targets D s
  have found : signature ∈ groups D := List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨s,reachable_source demand reached,rfl⟩)
  obtain ⟨j,chosen⟩ := List.mem_iff_get.mp found
  let group := members D signature
  have chosenSource : s ∈ group := by simp [group,members,signature]
  have zero : coordinate D H s s = 0 := by simp [D,H,coordinate_clip,edgeDistance_self]
  have left : nearest H (coordinate D H) s group = 0 := by
    simpa only [zero,Nat.le_zero] using nearest_le (H:=H) (row:=coordinate D H) (v:=s) chosenSource
  have right : H ≤ nearest H (coordinate D H) t group := by
    apply le_nearest
    intro r included
    have same : targets D r = signature := by
      simpa [group,members] using included
    have member : t ∈ targets D r := by rw [same]; exact mem_targets.mpr ⟨demand,reached⟩
    have far := (mem_targets.mp member).1
    have cap : coordinate D H r r+H ≤ coordinate D H r t := separates far
    exact (Nat.le_add_left H _).trans cap
  refine ⟨j,?_⟩
  change nearest H (coordinate D H) s (members D ((groups D).get j))+H ≤
    nearest H (coordinate D H) t (members D ((groups D).get j))
  rw [chosen]
  change nearest H (coordinate D H) s group+H ≤ nearest H (coordinate D H) t group
  simpa only [left,Nat.zero_add] using right

def groupCount (A : Adjacency n) (w : Weights n) : Nat := (groups (table A w)).length

/-- Share coordinates for sources with identical reachable demand targets. -/
def edgeCheckedAlignedFamily (A : Adjacency n) (w : Weights n) :
    Option (List (Finset (Fin n × Fin n))) :=
  let D := table A w
  let P := groupPotentials D (period w)
  AlignedPotentialBandFamily.checkedFamily A P (period_positive w) (originalArcQuota A w)

theorem edgeCheckedAlignedFamily_sound (A : Adjacency n) (w : Weights n)
    {cuts : List (Finset (Fin n × Fin n))} (chosen : edgeCheckedAlignedFamily A w = some cuts) :
    cuts.length = n+1 ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  let P := groupPotentials (table A w) (period w)
  obtain ⟨len, valid, marginal⟩ := AlignedPotentialBandFamily.checkedFamily_sound A P (period_positive w)
    (originalArcQuota A w) _ (fun e _ => originalArcQuota_le A w e) _ (groups_cover A w) chosen
  exact ⟨len,valid,fun e actual => (marginal e actual).trans_eq (by ring)⟩

/-- Form the groups on the retained graph and use the original graph's certified allowance. -/
def checkedAlignedAtOriginal (retained original : Adjacency n) (w : Weights n) :
    Option (List (Finset (Fin n × Fin n))) :=
  let D := table retained w
  let P := groupPotentials D (period w)
  AlignedPotentialBandFamily.checkedFamily retained P (period_positive w) (originalArcQuota original w)

theorem checkedAlignedAtOriginal_sound (retained original : Adjacency n) (w : Weights n)
    {cuts : List (Finset (Fin n × Fin n))} (chosen : checkedAlignedAtOriginal retained original w = some cuts) :
    cuts.length = n+1 ∧ (∀ X ∈ cuts, RationalEdgeDecomposition.Good retained w X) ∧
      ∀ e ∈ graphEdges (graph retained), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph original) (weights w)) : ℝ≥0))*weights w e := by
  let P := groupPotentials (table retained w) (period w)
  obtain ⟨len, valid, marginal⟩ := AlignedPotentialBandFamily.checkedFamily_sound retained P (period_positive w)
    (originalArcQuota original w) _ (fun e _ => originalArcQuota_le original w e) _ (groups_cover retained w) chosen
  refine ⟨len, ?_, fun e actual => (marginal e actual).trans_eq (by ring)⟩
  intro X listed
  obtain ⟨actual, separates⟩ := valid X listed
  exact ⟨actual,fun s t demand => separates s t ((RationalEdgeThresholds.demands_iff retained w (s,t)).mp demand)⟩

private theorem dedup_length_le {α : Type} [BEq α] (xs : List α) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => rfl
  | cons a remainder =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ
      ((dedup_length_le (remainder.filter fun b => !(b == a))).trans (List.length_filter_le _ _))
termination_by xs.length
decreasing_by exact Nat.lt_succ_iff.mpr (List.length_filter_le _ _)

theorem groupCount_le_sourceCount (A : Adjacency n) (w : Weights n) :
    groupCount A w ≤ sourceCount A w := by
  unfold groupCount sourceCount groups
  exact (dedup_length_le _).trans_eq (List.length_map _)

private theorem group_increment_sum (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) :
    let P := groupPotentials (table A w) (period w)
    (∑ j : Fin (groupCount A w), (P j e.2-P j e.1)) ≤ groupCount A w*scaled w e := by
  unfold groupCount
  intro P
  have step j : P j e.2-P j e.1 ≤ scaled w e := by
    apply Nat.sub_le_iff_le_add.mpr
    exact nearest_step (period w) (scaled w e) (coordinate (table A w) (period w)) e.1 e.2
      (fun s => Nat.sub_le_iff_le_add.mp (arc_step s e actual)) _
  exact (Finset.sum_le_sum (fun j _ => step j)).trans_eq (by simp)

/-- Coalesce all sources with the same nonempty reachable threshold target list. -/
def family (A : Adjacency n) (w : Weights n) : List (Finset (Fin n × Fin n)) :=
  let D := table A w
  let H := period w
  MultiplePotentialBands.family A (groupPotentials D H) H

theorem groupCount_zero_iff (A : Adjacency n) (w : Weights n) :
    groupCount A w = 0 ↔ RationalInstanceEdgeFactor.least A w = 0 := by
  rw [← sourceCount_zero_iff]
  unfold groupCount sourceCount
  rw [List.length_eq_zero_iff,List.length_eq_zero_iff]
  constructor
  · intro noGroups
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s present
    have member : targets (table A w) s ∈ groups (table A w) :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,present,rfl⟩)
    rw [noGroups] at member
    exact List.not_mem_nil member
  · intro noSources
    simp [groups,noSources]

/-- Check the combined increments on the actual arcs at an integer allowance. -/
def arcBudgetCheck (A : Adjacency n) (w : Weights n) (allowance : Nat) : Bool :=
  let P := groupPotentials (table A w) (period w)
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    !A[u.val][v.val] ||
      decide ((∑ j : Fin (groupCount A w), (P j v-P j u)) ≤ allowance*scaled w (u,v))

private theorem arcBudgetCheck_spec (A : Adjacency n) (w : Weights n) (allowance : Nat) :
    arcBudgetCheck A w allowance = true ↔
      let P := groupPotentials (table A w) (period w)
      ∀ e ∈ graphEdges (graph A), (∑ j : Fin (groupCount A w), (P j e.2-P j e.1)) ≤
        allowance*scaled w e := by
  simp only [arcBudgetCheck,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro checked e actual
    have listed : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
    exact (checked e.1 e.2).resolve_left (by simp [listed])
  · intro bounded u v
    cases h : A[u.val][v.val] with
    | false => exact Or.inl rfl
    | true => exact Or.inr (bounded (u,v) ((mem_graphEdges _ _).mpr h))

private theorem arcBudgetCheck_bound (A : Adjacency n) (w : Weights n) {allowance : Nat}
    (checked : arcBudgetCheck A w allowance = true) :
    let P := groupPotentials (table A w) (period w)
    ∀ e ∈ graphEdges (graph A), ((∑ j : Fin (groupCount A w), (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤
      (period w : ℝ≥0)*((allowance : ℝ≥0)*weights w e) := by
  intro P e actual
  have cast : ((∑ j : Fin (groupCount A w), (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤
      (allowance : ℝ≥0)*(scaled w e : ℝ≥0) := by
    exact_mod_cast (arcBudgetCheck_spec A w allowance).mp checked e actual
  rw [scaled_value] at cast
  exact cast.trans_eq (by ring)

/-- The smallest integer allowance that bounds the combined increments of
these actual potentials on every original arc. -/
def allowance (A : Adjacency n) (w : Weights n) : Nat :=
  let P := groupPotentials (table A w) (period w)
  (Finset.univ : Finset (Fin n × Fin n)).sup fun e =>
    if A[e.1.val][e.2.val] then (∑ j : Fin (groupCount A w), (P j e.2-P j e.1)) ⌈/⌉ scaled w e
    else 0

theorem arcBudgetCheck_iff_allowance (A : Adjacency n) (w : Weights n) (k : Nat) :
    arcBudgetCheck A w k = true ↔ allowance A w ≤ k := by
  rw [arcBudgetCheck_spec]
  let P := groupPotentials (table A w) (period w)
  let increments := fun e : Fin n × Fin n => ∑ j : Fin (groupCount A w), (P j e.2-P j e.1)
  have localCap (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
      increments e ⌈/⌉ scaled w e ≤ k ↔ increments e ≤ k*scaled w e := by
    by_cases zero : scaled w e = 0
    · have absent : increments e = 0 := by
        have cap := group_increment_sum A w e actual
        simpa only [zero,mul_zero,Nat.le_zero] using cap
      simp [zero,absent]
    · rw [ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero zero),mul_comm]
  change (∀ e ∈ graphEdges (graph A), increments e ≤ k*scaled w e) ↔ _
  unfold allowance
  dsimp only
  rw [Finset.sup_le_iff]
  constructor
  · intro cap e _
    cases h : A[e.1.val][e.2.val] with
    | false => simp
    | true =>
      have actual : e ∈ graphEdges (graph A) := (mem_graphEdges _ _).mpr h
      simpa only [h,ite_true] using (localCap e actual).mpr (cap e actual)
  · intro cap e actual
    have h : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
    exact (localCap e actual).mp (by simpa only [h,ite_true] using cap e (Finset.mem_univ _))

theorem allowance_checked (A : Adjacency n) (w : Weights n) :
    arcBudgetCheck A w (allowance A w) = true :=
  (arcBudgetCheck_iff_allowance A w _).mpr le_rfl

theorem least_le_allowance (A : Adjacency n) (w : Weights n) :
    RationalInstanceEdgeFactor.least A w ≤ allowance A w := by
  let P := groupPotentials (table A w) (period w)
  exact RationalInstanceEdgeFactor.least_le_of_factor A w _
    (MultiplePotentialBands.ideal_factor A P (period_positive w) (weights w) (allowance A w)
      (arcBudgetCheck_bound A w (allowance_checked A w)) (groups_cover A w))

theorem arcBudgetCheck_count (A : Adjacency n) (w : Weights n) :
    arcBudgetCheck A w (groupCount A w) = true :=
  (arcBudgetCheck_spec A w _).mpr (group_increment_sum A w)

theorem family_checked_marginal (A : Adjacency n) (w : Weights n) {allowance : Nat}
    (checked : arcBudgetCheck A w allowance = true) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(2*(allowance : ℝ≥0))*weights w e := by
  intro e actual
  let P := groupPotentials (table A w) (period w)
  let cap := (allowance : ℝ≥0)*weights w e
  exact (MultiplePotentialBands.family_marginal A P (period_positive w) e.1 e.2 cap
    (arcBudgetCheck_bound A w checked e actual)).trans_eq (by
      dsimp only [cap,family]
      ring)

set_option maxHeartbeats 800000 in
theorem family_spec (A : Adjacency n) (w : Weights n) :
    0 < (family A w).length ∧ (family A w).length ≤ 2*(groupCount A w*n+1) ∧
      (∀ X ∈ family A w, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(2*(groupCount A w : ℝ≥0))*weights w e := by
  let P := groupPotentials (table A w) (period w)
  have positive := period_positive w
  have horizon := MultiplePotentialBands.horizon A P positive
  exact ⟨horizon.1,horizon.2,MultiplePotentialBands.family_cuts A P positive _ (groups_cover A w),
    family_checked_marginal A w (arcBudgetCheck_count A w)⟩

/-- Disjoint increments can certify the exact factor even with several groups. -/
def checkedExactFactor (A : Adjacency n) (w : Weights n) : Option Nat :=
  if arcBudgetCheck A w 1 then some (if groupCount A w = 0 then 0 else 1) else none

theorem checkedExactFactor_value (A : Adjacency n) (w : Weights n) {factor : Nat}
    (returned : checkedExactFactor A w = some factor) : factor = RationalInstanceEdgeFactor.least A w := by
  unfold checkedExactFactor at returned
  split at returned
  · rename_i accepted
    obtain rfl := Option.some.inj returned
    let P := groupPotentials (table A w) (period w)
    have cap (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
        ((∑ j : Fin (groupCount A w), (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤
        (period w : ℝ≥0)*weights w e := by
      simpa only [Nat.cast_one,one_mul] using arcBudgetCheck_bound A w accepted e actual
    have one := MultiplePotentialBands.factor_one A P (period_positive w) (weights w) cap (groups_cover A w)
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1 (by simpa only [Nat.cast_one] using one)
    by_cases empty : groupCount A w = 0
    · simp [empty,(groupCount_zero_iff A w).mp empty]
    · simp only [empty,ite_false]
      have nonzero := mt (groupCount_zero_iff A w).mpr empty
      omega
  · contradiction

theorem checkedExactFactor_complete_single (A : Adjacency n) (w : Weights n)
    (small : groupCount A w ≤ 1) :
    checkedExactFactor A w = some (RationalInstanceEdgeFactor.least A w) := by
  have accepted : arcBudgetCheck A w 1 = true := (arcBudgetCheck_spec A w 1).mpr fun e actual =>
    (group_increment_sum A w e actual).trans (Nat.mul_le_mul_right (scaled w e) small)
  have result : checkedExactFactor A w = some (if groupCount A w = 0 then 0 else 1) := by
    simp [checkedExactFactor,accepted]
  rw [result,checkedExactFactor_value A w result]

theorem family_original_factor (A : Adjacency n) (w : Weights n)
    (enough : 2*groupCount A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  apply ((family_spec A w).2.2.2 e actual).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast enough) bot_le) bot_le

theorem family_single_group (A : Adjacency n) (w : Weights n) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w)) (single : groupCount A w ≤ 1) :
    (family A w).length ≤ 2*(n+1) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  have short := (family_spec A w).2.1
  have fit : groupCount A w*n ≤ n := by simpa using Nat.mul_le_mul_right n single
  have factor := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  exact ⟨short.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right fit 1)),
    family_original_factor A w (by omega)⟩

private def familyFrom (A : Adjacency n) (period : Nat)
    (flag : Fin n → Fin n → Bool) (coordinates : Fin n → Fin n → Nat) :
    List (Finset (Fin n × Fin n)) :=
  let vertices := List.finRange n
  let signature := fun s => vertices.filter (flag s)
  let grouped := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
  let locations := fun i : Fin grouped.length => vertices.filter fun s => signature s == grouped.get i
  MultiplePotentialBands.family A (fun i v => nearest period coordinates v (locations i)) period

private theorem family_eq_from (A : Adjacency n) (w : Weights n) :
    family A w = familyFrom A (period w)
      (fun s t => (((table A w).get s).get t).elim false (fun d => decide (1 ≤ d)))
      (coordinate (table A w) (period w)) := rfl

private theorem flags_eq (A : Adjacency n) (w : Weights n) (period : BinaryArithmetic.Bits) :
    (fun s t : Fin n => (((MeasuredDistanceCoordinates.build A w period).1.get s).get t).1) =
      (fun s t : Fin n => (((table A w).get s).get t).elim false (fun d => decide (1 ≤ d))) := by
  funext s t
  rw [MeasuredDistanceCoordinates.build_value]
  change decide (∃ r ∈ distance A w (s,t), 1 ≤ r) =
    ((table A w)[s.val][t.val]).elim false (fun d => decide (1 ≤ d))
  rw [table_cell]
  cases result : distance A w (s,t) with
  | none => simp
  | some q =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.mem_some_iff,Option.elim,decide_eq_true_eq]
    exact ⟨by rintro ⟨_,rfl,far⟩; exact far, fun far => ⟨q,rfl,far⟩⟩

private theorem coordinates_eq (A : Adjacency n) (w : Weights n) (period : BinaryArithmetic.Bits) :
    (fun s t : Fin n => (((MeasuredDistanceCoordinates.build A w period).1.get s).get t).2) =
      coordinate (table A w) (BinaryArithmetic.value period) := by
  funext s t
  rw [MeasuredDistanceCoordinates.build_value]
  simp only [coordinate,table_cell,MeasuredClippedCoordinate.clipped,conditionalClip]

/-- Use the stored reachability flags and integer coordinates for grouping.
The charged preparation is the original directed graph's binary phase. -/
def familyFromMeasured (A : Adjacency n) (w : Weights n) :
    List (Finset (Fin n × Fin n)) :=
  let period := MeasuredPotentialPeriod.evaluate w
  let H := BinaryNaturalView.decode period.1
  let entries := (MeasuredDistanceCoordinates.build A w period.1).1
  familyFrom A H.1
    (fun s t => ((entries.get s).get t).1) (fun s t => ((entries.get s).get t).2)

theorem familyFromMeasured_eq (A : Adjacency n) (w : Weights n) :
    familyFromMeasured A w = family A w := by
  unfold familyFromMeasured
  dsimp only
  rw [flags_eq,coordinates_eq,BinaryNaturalView.decode_value,MeasuredPotentialPeriod.evaluate_value]
  exact (family_eq_from A w).symm

abbrev FamilyOutput (n : Nat) := List (Finset (Fin n × Fin n))

/-- Build the original grouped family while retaining the measured
parser-to-coordinates fee. The grouping and cut-list work is separate. -/
def familyOnSource (source : BinaryArithmetic.Bits) : Option (Σ n, FamilyOutput n) × Nat :=
  let reached := MeasuredDistanceCoordinates.prepare source
  (reached.1.map (fun ⟨n,A,H,entries⟩ =>
    ⟨n,familyFrom A H (fun s t => ((entries.get s).get t).1) (fun s t => ((entries.get s).get t).2)⟩),
    reached.2)

theorem familyOnSource_value (source : BinaryArithmetic.Bits) :
    (familyOnSource source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ => ⟨n,family A w⟩ := by
  unfold familyOnSource
  dsimp only
  rw [MeasuredDistanceCoordinates.prepare_reached,Option.map_map]
  congr 1
  funext parsed
  obtain ⟨n,A,w⟩ := parsed
  exact congrArg (Sigma.mk n) (familyFromMeasured_eq A w)

theorem familyOnSource_preparation_paid (source : BinaryArithmetic.Bits) :
    (familyOnSource source).2 ≤ MeasuredDistanceCoordinates.prepareBudget source.length :=
  MeasuredDistanceCoordinates.prepare_paid source

private theorem nearest_eq_foldr (H : Nat) (coordinates : Fin n → Fin n → Nat)
    (v : Fin n) (xs : List (Fin n)) :
    nearest H coordinates v xs = xs.foldr (fun s tail => min (coordinates s v) tail) H := by
  induction xs with
  | nil => rfl
  | cons s rest ih => simp only [nearest,List.foldr_cons,ih]

theorem familyOnSource_foldr (source : BinaryArithmetic.Bits) :
    (familyOnSource source).1 = (MeasuredDistanceCoordinates.prepare source).1.map
      (fun ⟨n,A,H,entries⟩ =>
        let vertices := List.finRange n
        let flag := fun s t => ((entries.get s).get t).1
        let signature := fun s => vertices.filter (flag s)
        let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
        let positions := fun (j : Fin keys.length) (v : Fin n) =>
          (vertices.filter fun s => signature s == keys.get j).foldr
            (fun s tail => min ((entries.get s).get v).2 tail) H
        ⟨n,MultiplePotentialBands.family A positions H⟩) := by
  simp only [familyOnSource,familyFrom,nearest_eq_foldr]

theorem groupCount_fromFlags (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits) :
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    (((vertices.filter fun s => vertices.any (flag s)).map fun s => vertices.filter (flag s)).eraseDups).length =
      groupCount A w := by
  have flagCell (s t : Fin n) := congrFun (congrFun (flags_eq A w periodBits) s) t
  simp only [flagCell]
  rfl

theorem family_fromEntries (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits)
    (periodEq : BinaryArithmetic.value periodBits = period w) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    let positions := fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min ((entries.get s).get v).2 tail) H
    MultiplePotentialBands.family A positions H = family A w := by
  let assemble (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat) (H : Nat) :=
    let vertices := List.finRange n
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    MultiplePotentialBands.family A (fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min (coords s v) tail) H) H
  let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
  change assemble (fun s t => ((entries.get s).get t).1)
    (fun s t => ((entries.get s).get t).2) (BinaryArithmetic.value periodBits) = _
  unfold entries
  rw [flags_eq,coordinates_eq,periodEq]
  simpa only [assemble,familyFrom,nearest_eq_foldr] using (family_eq_from A w).symm

set_option maxHeartbeats 1000000 in
private theorem applyAligned_fromEntries (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits)
    (periodEq : BinaryArithmetic.value periodBits = period w) (positive : 0 < BinaryArithmetic.value periodBits)
    {Result : Type} (consume : ∀ {k H : Nat}, (Fin k → Fin n → Nat) → 0 < H → Result) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    let positions := fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min ((entries.get s).get v).2 tail) H
    consume positions positive = consume (groupPotentials (table A w) (period w)) (period_positive w) := by
  let assemble (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat) (H : Nat) (pos : 0 < H) :=
    let vertices := List.finRange n
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    consume (fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min (coords s v) tail) H) pos
  let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
  change assemble (fun s t => ((entries.get s).get t).1)
    (fun s t => ((entries.get s).get t).2) (BinaryArithmetic.value periodBits) positive = _
  unfold entries
  rw [flags_eq,coordinates_eq]
  suffices assemble (fun s t => (((table A w).get s).get t).elim false (fun d => decide (1 ≤ d)))
      (coordinate (table A w) (period w)) (period w) (period_positive w) =
      consume (groupPotentials (table A w) (period w)) (period_positive w) by
    revert positive
    rw [periodEq]
    intro positive
    exact this
  let D := table A w
  let H := period w
  let P : Fin (groups D).length → Fin n → Nat := fun j v =>
    (members D ((groups D).get j)).foldr (fun s tail => min (coordinate D H s v) tail) H
  change consume P (period_positive w) = consume (groupPotentials D H) (period_positive w)
  have same : P = groupPotentials D H := by
    funext j v
    exact (nearest_eq_foldr H (coordinate D H) v (members D ((groups D).get j))).symm
  rw [same]

set_option maxHeartbeats 1000000 in
theorem alignedFamily_fromEntries (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits)
    (periodEq : BinaryArithmetic.value periodBits = period w) (positive : 0 < BinaryArithmetic.value periodBits)
    {cuts : List (Finset (Fin n × Fin n))} (chosen : edgeCheckedAlignedFamily A w = some cuts) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    let positions := fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min ((entries.get s).get v).2 tail) H
    AlignedPotentialBandFamily.family A positions positive = cuts := by
  have same := applyAligned_fromEntries A w periodBits periodEq positive
    (fun P p => AlignedPotentialBandFamily.family A P p)
  refine same.trans ?_
  unfold edgeCheckedAlignedFamily AlignedPotentialBandFamily.checkedFamily at chosen
  dsimp only at chosen
  split at chosen
  · exact Option.some.inj chosen
  · contradiction

set_option maxHeartbeats 1000000 in
theorem checkedAlignedFamily_fromEntries (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits)
    (periodEq : BinaryArithmetic.value periodBits = period w) (positive : 0 < BinaryArithmetic.value periodBits)
    :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    let positions := fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min ((entries.get s).get v).2 tail) H
    AlignedPotentialBandFamily.checkedFamily A positions positive
      (fun e => 4 * RationalCheckedCorridorFamily.lowerFactor n (RationalEdgeDecomposition.originalTotal A w) * scaled w e) =
      edgeCheckedAlignedFamily A w :=
  applyAligned_fromEntries A w periodBits periodEq positive
    (fun P p => AlignedPotentialBandFamily.checkedFamily A P p (originalArcQuota A w))

theorem checkedAlignedAtOriginal_fromEntries (retained original : Adjacency n) (w : Weights n)
    (periodBits : BinaryArithmetic.Bits) (periodEq : BinaryArithmetic.value periodBits = period w)
    (positive : 0 < BinaryArithmetic.value periodBits) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build retained w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let signature := fun s => vertices.filter (flag s)
    let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
    let positions := fun (j : Fin keys.length) (v : Fin n) =>
      (vertices.filter fun s => signature s == keys.get j).foldr
        (fun s tail => min ((entries.get s).get v).2 tail) H
    AlignedPotentialBandFamily.checkedFamily retained positions positive
      (fun e => 4 * RationalCheckedCorridorFamily.lowerFactor n
        (RationalEdgeDecomposition.originalTotal original w) * scaled w e) =
      checkedAlignedAtOriginal retained original w :=
  applyAligned_fromEntries retained w periodBits periodEq positive
    (fun P pos => AlignedPotentialBandFamily.checkedFamily retained P pos (originalArcQuota original w))

end Grouped

namespace Compatible

private def allows (D : DistanceTable n) (H : Nat) (s r : Fin n) : Bool :=
  ((Grouped.targets D s).all fun t => decide (H ≤ coordinate D H r t)) &&
    ((Grouped.targets D r).all fun t => decide (H ≤ coordinate D H s t))

private def place (D : DistanceTable n) (H : Nat) (s : Fin n) :
    List (List (Fin n)) → List (List (Fin n))
  | [] => [[s]]
  | g::gs => if g.all (allows D H s) then (s::g)::gs else g::place D H s gs

private def merge (D : DistanceTable n) (H : Nat) : List (Fin n) → List (List (Fin n))
  | [] => []
  | s::ss => place D H s (merge D H ss)

private theorem place_eq_reference (D : DistanceTable n) (H : Nat) (s : Fin n)
    (groups : List (List (Fin n))) :
    place D H s groups = MeasuredCompatiblePlacement.placeReference (allows D H) s groups := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [place, MeasuredCompatiblePlacement.placeReference, ih]

private theorem merge_eq_reference (D : DistanceTable n) (H : Nat) (rows : List (Fin n)) :
    merge D H rows = MeasuredCompatiblePlacement.reference (allows D H) rows := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [merge, MeasuredCompatiblePlacement.reference, place_eq_reference, ih]

private def fits (D : DistanceTable n) (H : Nat) (g : List (Fin n)) : Prop :=
  ∀ s ∈ g, ∀ r ∈ g, ∀ t ∈ Grouped.targets D s, H ≤ coordinate D H r t

private theorem self (A : Adjacency n) (w : Weights n) (s : Fin n)
    (t : Fin n) (target : t ∈ Grouped.targets (table A w) s) :
    period w ≤ coordinate (table A w) (period w) s t :=
  (Nat.le_add_left _ _).trans (separates (Grouped.mem_targets.mp target).1)

private theorem place_fits (D : DistanceTable n) (H : Nat) (s : Fin n)
    (selfFit : ∀ t ∈ Grouped.targets D s, H ≤ coordinate D H s t)
    (groups : List (List (Fin n))) (prior : ∀ g ∈ groups, fits D H g) :
    ∀ g ∈ place D H s groups, fits D H g := by
  induction groups with
  | nil =>
    intro g member
    have same : g = [s] := by simpa [place] using member
    subst g
    simpa [fits] using selfFit
  | cons g gs ih =>
    have oldHead := prior g List.mem_cons_self
    have oldTail : ∀ k ∈ gs, fits D H k := fun k mem => prior k (List.mem_cons_of_mem _ mem)
    simp only [place]
    split
    · rename_i joined
      intro k member
      rcases List.mem_cons.mp member with rfl | tail
      · intro u uMember v vMember t target
        rcases List.mem_cons.mp uMember with rfl | uOld <;>
          rcases List.mem_cons.mp vMember with rfl | vOld
        · exact selfFit t target
        · have check := List.all_eq_true.mp joined v vOld
          have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).1 t target
          exact of_decide_eq_true test
        · have check := List.all_eq_true.mp joined u uOld
          have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 t target
          exact of_decide_eq_true test
        · exact oldHead u uOld v vOld t target
      · exact oldTail k tail
    · intro k member
      rcases List.mem_cons.mp member with rfl | later
      · exact oldHead
      · exact ih oldTail k later

private theorem place_covers (D : DistanceTable n) (H : Nat) (s : Fin n)
    (groups : List (List (Fin n))) (v : Fin n)
    (listed : v = s ∨ ∃ g ∈ groups, v ∈ g) :
    ∃ g ∈ place D H s groups, v ∈ g := by
  induction groups with
  | nil =>
    have same : v = s := by simpa using listed
    subst v
    exact ⟨[s], by simp [place], by simp⟩
  | cons g gs ih =>
    simp only [place]
    split
    · rcases listed with rfl | ⟨k, present, inside⟩
      · exact ⟨v::g, List.mem_cons_self, List.mem_cons_self⟩
      · rcases List.mem_cons.mp present with rfl | later
        · exact ⟨s::k, List.mem_cons_self, List.mem_cons_of_mem _ inside⟩
        · exact ⟨k, List.mem_cons_of_mem _ later, inside⟩
    · rcases listed with rfl | ⟨k, present, inside⟩
      · obtain ⟨k, found, member⟩ := ih (Or.inl rfl)
        exact ⟨k, List.mem_cons_of_mem _ found, member⟩
      · rcases List.mem_cons.mp present with rfl | later
        · exact ⟨k, List.mem_cons_self, inside⟩
        · obtain ⟨j, found, member⟩ := ih (Or.inr ⟨k, later, inside⟩)
          exact ⟨j, List.mem_cons_of_mem _ found, member⟩

private theorem merge_fits (A : Adjacency n) (w : Weights n) (rows : List (Fin n)) :
    ∀ g ∈ merge (table A w) (period w) rows, fits (table A w) (period w) g := by
  induction rows with
  | nil => simp [merge]
  | cons s ss ih => exact place_fits _ _ s (self A w s) _ ih

private theorem merge_covers (D : DistanceTable n) (H : Nat) (rows : List (Fin n))
    (s : Fin n) (listed : s ∈ rows) : ∃ g ∈ merge D H rows, s ∈ g := by
  induction rows with
  | nil => simp at listed
  | cons r rs ih =>
    apply place_covers
    exact (List.mem_cons.mp listed).imp_right ih

private def groups (D : DistanceTable n) (H : Nat) := merge D H (sources D)

private def potentials (D : DistanceTable n) (H : Nat) : Fin (groups D H).length → Fin n → Nat :=
  let chosen := groups D H
  fun j v => Grouped.nearest H (coordinate D H) v (chosen.get j)

private theorem covers (A : Adjacency n) (w : Weights n) :
    let P := potentials (table A w) (period w)
    ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period w ≤ P j t := by
  intro P s t demand reached
  obtain ⟨group, present, member⟩ :=
    merge_covers (table A w) (period w) (sources (table A w)) s (reachable_source demand reached)
  obtain ⟨j, groupEq⟩ := List.mem_iff_get.mp present
  have zero : coordinate (table A w) (period w) s s = 0 := by
    simp [coordinate_clip, edgeDistance_self]
  have left : Grouped.nearest (period w) (coordinate (table A w) (period w)) s group = 0 :=
    Nat.le_zero.mp (zero ▸ Grouped.nearest_le member)
  have right : period w ≤ Grouped.nearest (period w) (coordinate (table A w) (period w)) t group :=
    Grouped.le_nearest (fun r found => merge_fits A w _ group present s member r found t
      (Grouped.mem_targets.mpr ⟨demand, reached⟩))
  refine ⟨j, ?_⟩
  change Grouped.nearest (period w) (coordinate (table A w) (period w)) s
      ((groups (table A w) (period w)).get j) + period w ≤
    Grouped.nearest (period w) (coordinate (table A w) (period w)) t
      ((groups (table A w) (period w)).get j)
  rw [show (groups (table A w) (period w)).get j = group from groupEq, left, Nat.zero_add]
  exact right

/-- Merge sources when every distance to the other source's demand targets is at least one. -/
def checkedAlignedAtOriginal (retained original : Adjacency n) (w : Weights n) :
    Option (List (Finset (Fin n × Fin n))) :=
  AlignedPotentialBandFamily.checkedFamily retained (potentials (table retained w) (period w))
    (period_positive w) (originalArcQuota original w)

theorem checkedAlignedAtOriginal_sound (retained original : Adjacency n) (w : Weights n)
    {cuts : List (Finset (Fin n × Fin n))} (chosen : checkedAlignedAtOriginal retained original w = some cuts) :
    cuts.length = n+1 ∧ (∀ X ∈ cuts, RationalEdgeDecomposition.Good retained w X) ∧
      ∀ e ∈ graphEdges (graph retained), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : ℕ)*(8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph original) (weights w)) : ℝ≥0))*weights w e := by
  let P := potentials (table retained w) (period w)
  obtain ⟨len, valid, marginal⟩ := AlignedPotentialBandFamily.checkedFamily_sound retained P (period_positive w)
    (originalArcQuota original w) _ (fun e _ => originalArcQuota_le original w e) _ (covers retained w) chosen
  refine ⟨len, ?_, fun e actual => (marginal e actual).trans_eq (by ring)⟩
  intro X listed
  obtain ⟨actual, separates⟩ := valid X listed
  exact ⟨actual,fun s t demand => separates s t ((RationalEdgeThresholds.demands_iff retained w (s,t)).mp demand)⟩

set_option maxHeartbeats 1000000 in
theorem applyAligned_fromEntries (A : Adjacency n) (w : Weights n) (periodBits : BinaryArithmetic.Bits)
    (periodEq : BinaryArithmetic.value periodBits = period w) (positive : 0 < BinaryArithmetic.value periodBits)
    {Result : Type} (consume : ∀ {k H : Nat}, (Fin k → Fin n → Nat) → 0 < H → Result) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let coords := fun s t => ((entries.get s).get t).2
    let formed := MeasuredCompatiblePlacement.reference (fun s r =>
      ((vertices.filter (flag s)).all fun t => decide (H ≤ coords r t)) &&
      ((vertices.filter (flag r)).all fun t => decide (H ≤ coords s t)))
      (vertices.filter fun s => vertices.any (flag s))
    let positions := fun (j : Fin formed.length) (v : Fin n) =>
      (formed.get j).foldr (fun s tail => min (coords s v) tail) H
    consume positions positive =
      consume (potentials (table A w) (period w)) (period_positive w) := by
  let assemble (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat) (H : Nat) (pos : 0 < H) :=
    let vertices := List.finRange n
    let formed := MeasuredCompatiblePlacement.reference (fun s r =>
      ((vertices.filter (flag s)).all fun t => decide (H ≤ coords r t)) &&
      ((vertices.filter (flag r)).all fun t => decide (H ≤ coords s t)))
      (vertices.filter fun s => vertices.any (flag s))
    consume (fun (j : Fin formed.length) (v : Fin n) =>
      (formed.get j).foldr (fun s tail => min (coords s v) tail) H) pos
  let entries := (MeasuredDistanceCoordinates.build A w periodBits).1
  change assemble (fun s t => ((entries.get s).get t).1) (fun s t => ((entries.get s).get t).2)
    (BinaryArithmetic.value periodBits) positive = _
  unfold entries
  rw [Grouped.flags_eq, Grouped.coordinates_eq]
  suffices assemble (fun s t => (((table A w).get s).get t).elim false (fun d => decide (1 ≤ d)))
      (coordinate (table A w) (period w)) (period w) (period_positive w) =
      consume (potentials (table A w) (period w)) (period_positive w) by
    revert positive
    rw [periodEq]
    intro positive
    exact this
  let D := table A w
  let H := period w
  let formed := MeasuredCompatiblePlacement.reference (allows D H) (sources D)
  change consume
    (fun (j : Fin formed.length) v => (formed.get j).foldr (fun s tail => min (coordinate D H s v) tail) H)
    (period_positive w) = consume (potentials D H) (period_positive w)
  have same : formed = groups D H := (merge_eq_reference D H (sources D)).symm
  change _ = consume
    (fun (j : Fin (groups D H).length) v => Grouped.nearest H (coordinate D H) v ((groups D H).get j))
    (period_positive w)
  simp only [Grouped.nearest_eq_foldr]
  exact congrArg (fun gs : List (List (Fin n)) => consume
    (fun (j : Fin gs.length) v => (gs.get j).foldr (fun s tail => min (coordinate D H s v) tail) H)
    (period_positive w)) same

theorem checkedAlignedAtOriginal_fromEntries (retained original : Adjacency n) (w : Weights n)
    (periodBits : BinaryArithmetic.Bits) (periodEq : BinaryArithmetic.value periodBits = period w)
    (positive : 0 < BinaryArithmetic.value periodBits) :
    let H := BinaryArithmetic.value periodBits
    let entries := (MeasuredDistanceCoordinates.build retained w periodBits).1
    let vertices := List.finRange n
    let flag := fun s t => ((entries.get s).get t).1
    let coords := fun s t => ((entries.get s).get t).2
    let formed := MeasuredCompatiblePlacement.reference (fun s r =>
      ((vertices.filter (flag s)).all fun t => decide (H ≤ coords r t)) &&
      ((vertices.filter (flag r)).all fun t => decide (H ≤ coords s t)))
      (vertices.filter fun s => vertices.any (flag s))
    let positions := fun (j : Fin formed.length) (v : Fin n) =>
      (formed.get j).foldr (fun s tail => min (coords s v) tail) H
    AlignedPotentialBandFamily.checkedFamily retained positions positive
      (fun e => 4 * RationalCheckedCorridorFamily.lowerFactor n
        (RationalEdgeDecomposition.originalTotal original w) * scaled w e) =
      checkedAlignedAtOriginal retained original w :=
  applyAligned_fromEntries retained w periodBits periodEq positive
    (fun P pos => AlignedPotentialBandFamily.checkedFamily retained P pos (originalArcQuota original w))

end Compatible
end DirectedFlowCutGap.DistancePotentialCover
