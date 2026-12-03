import DirectedFlowCutGap.MultiplePotentialBands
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
  Vector.ofFn fun s => Vector.ofFn fun v => distance A w (s,v)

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
  simp only [coordinate,table,Vector.getElem_ofFn,Fin.eta]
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
  simp only [table,Vector.getElem_ofFn,Fin.eta]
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
  simp only [table,Vector.getElem_ofFn,Fin.eta] at hits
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

end DirectedFlowCutGap.DistancePotentialCover
