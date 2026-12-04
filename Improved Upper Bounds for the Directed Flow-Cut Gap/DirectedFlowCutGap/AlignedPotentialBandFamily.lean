import DirectedFlowCutGap.PotentialBandGapCounts
import DirectedFlowCutGap.FloorFrequencyFamily
import DirectedFlowCutGap.RationalExactEdgeOracle

/-! Align independently rounded shifts for several potentials on one vertex-sized index. -/
namespace DirectedFlowCutGap.AlignedPotentialBandFamily

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
open PotentialBandCut (band cut breaks gapFrequency)

private theorem gap_total {n period : ℕ} (potential : Fin n → ℕ) (positive : 0 < period) :
    (∑ r ∈ breaks potential period, gapFrequency potential period r) = period := by
  calc
    _ = ∑ r ∈ breaks potential period, PotentialBandCut.frequency potential period r :=
      Finset.sum_congr rfl (fun _ listed => PotentialBandCut.gap_frequency_eq positive listed)
    _ = _ := PotentialBandCut.frequency_total potential period

def shifts {n : ℕ} (potential : Fin n → ℕ) (period : ℕ) : List ℕ :=
  FloorFrequencyFamily.fixed (breaks potential period) (n+1) period (gapFrequency potential period)

theorem shifts_length {n period : ℕ} (potential : Fin n → ℕ) (positive : 0 < period) :
    (shifts potential period).length = n+1 :=
  FloorFrequencyFamily.fixed_length _ _ (PotentialBandCut.breaks_card potential period) positive
    (gap_total potential positive)

def atShift {n period : ℕ} (potential : Fin n → ℕ) (positive : 0 < period) (i : Fin (n+1)) : ℕ :=
  (shifts potential period).get (Fin.cast (shifts_length potential positive).symm i)

def cutAt {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (i : Fin (n+1)) : Finset (Edge n) :=
  Finset.univ.biUnion fun j => cut A (P j) period (atShift (P j) positive i)

theorem cutAt_edges {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (i : Fin (n+1)) : cutAt A P positive i ⊆ graphEdges (graph A) := by
  intro e member
  obtain ⟨j,_,included⟩ := Finset.mem_biUnion.mp member
  exact PotentialBandCut.cut_edges A (P j) period _ included

theorem cutAt_demands {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (demands : Set (Edge n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      ∃ j, P j s+period ≤ P j t) (i : Fin (n+1)) :
    IsIntegralEdgeCut (graph A) (cutAt A P positive i) demands := by
  intro s t far path
  obtain ⟨j,wide⟩ := separated s t far ⟨path⟩
  let pairs : Set (Edge n) := {e | P j e.1+period ≤ P j e.2}
  have covers := PotentialBandCut.cut_demands A (P j) positive (atShift (P j) positive i) pairs
    (fun _ _ h _ => h)
  obtain ⟨e,onPath,selected⟩ := covers s t wide path
  exact ⟨e,onPath,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,selected⟩⟩

private theorem count_get {A : Type} (rows : List A) {slots : ℕ} (length : rows.length = slots)
    (found : A → Prop) [DecidablePred found] :
    (Finset.univ.filter fun i : Fin slots => found (rows.get (Fin.cast length.symm i))).card =
      rows.countP (fun x => decide (found x)) := by
  subst slots
  let indices := List.finRange rows.length
  have enum : indices.map rows.get = rows := by
    change (List.ofFn fun i : Fin rows.length => i).map rows.get = rows
    rw [List.map_ofFn]
    exact List.ofFn_get rows
  have univ : indices.toFinset = Finset.univ := by ext i; simp [indices]
  calc
    _ = (indices.toFinset.filter fun i : Fin rows.length => found (rows.get i)).card := by
      rw [univ]
      rfl
    _ = indices.countP (fun i : Fin rows.length => decide (found (rows.get i))) :=
      (List.nodup_finRange rows.length).card_eq_countP
    _ = (indices.map rows.get).countP (fun value => decide (found value)) := by
      simp only [List.countP_map, Function.comp_def]
    _ = _ := congrArg (List.countP (fun value => decide (found value))) enum

private theorem count_shift {n period : ℕ} (A : Adjacency n) (p : Fin n → ℕ) (positive : 0 < period)
    (u v : Fin n) :
    period*(Finset.univ.filter fun i => (u,v) ∈ cut A p period (atShift p positive i)).card ≤
      2*(n+1)*(p v-p u) := by
  rw [show (Finset.univ.filter fun i => (u,v) ∈ cut A p period (atShift p positive i)).card =
    (shifts p period).countP (fun r => decide ((u,v) ∈ cut A p period r)) from
      count_get (shifts p period) (shifts_length p positive) (fun r => (u,v) ∈ cut A p period r)]
  have quota := FloorFrequencyFamily.fixed_event_bound (breaks p period) (n+1) period (gapFrequency p period)
    (fun r => decide ((u,v) ∈ cut A p period r))
  simp only [decide_eq_true_eq] at quota
  have gaps : (∑ r ∈ (breaks p period).filter (fun r => (u,v) ∈ cut A p period r), gapFrequency p period r) =
      ((Finset.range period).filter (fun r => (u,v) ∈ cut A p period r)).card :=
    (Finset.sum_congr rfl (fun _ listed => PotentialBandCut.gap_frequency_eq positive
      (Finset.mem_filter.mp listed).1)).trans (PotentialBandCut.frequency_cut A p positive u v)
  rw [gaps] at quota
  by_cases mono : p u ≤ p v
  · exact quota.trans (Nat.mul_le_mul_left _ (PotentialBandCut.edge_count A p positive u v mono))
  · have absent : ((Finset.range period).filter fun r => (u,v) ∈ cut A p period r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      have crossed := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.2
      have backward : band period r (p v) ≤ band period r (p u) :=
        Nat.div_le_div_right (Nat.add_le_add_right (le_of_not_ge mono) r)
      exact (not_lt_of_ge backward) crossed
    rw [absent, Finset.card_empty, Nat.mul_zero] at quota
    exact quota.trans (Nat.zero_le _)

theorem edge_count {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (u v : Fin n) : period*(Finset.univ.filter fun i => (u,v) ∈ cutAt A P positive i).card ≤
      2*(n+1)*(∑ j, (P j v-P j u)) := by
  let hits (j : Fin k) := Finset.univ.filter fun i => (u,v) ∈ cut A (P j) period (atShift (P j) positive i)
  have subset : (Finset.univ.filter fun i => (u,v) ∈ cutAt A P positive i) ⊆ Finset.univ.biUnion hits := by
    intro i member
    obtain ⟨j,_,selected⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp member).2
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩⟩
  calc
    _ ≤ period*(∑ j, (hits j).card) := Nat.mul_le_mul_left _ ((Finset.card_le_card subset).trans Finset.card_biUnion_le)
    _ = ∑ j, period*(hits j).card := Finset.mul_sum ..
    _ ≤ ∑ j, 2*(n+1)*(P j v-P j u) := Finset.sum_le_sum (fun j _ => count_shift A (P j) positive u v)
    _ = _ := (Finset.mul_sum ..).symm

theorem marginal {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (u v : Fin n) (allowance : ℝ≥0)
    (fits : ((∑ j : Fin k, (P j v-P j u) : ℕ) : ℝ≥0) ≤ (period : ℝ≥0)*allowance) :
    ((Finset.univ.filter fun i => (u,v) ∈ cutAt A P positive i).card : ℝ≥0) ≤
      2*(n+1 : ℕ)*allowance := by
  have count : (period : ℝ≥0)*((Finset.univ.filter fun i => (u,v) ∈ cutAt A P positive i).card : ℝ≥0) ≤
      2*(n+1 : ℕ)*((∑ j : Fin k, (P j v-P j u) : ℕ) : ℝ≥0) := by
    exact_mod_cast edge_count A P positive u v
  have nonzero : (0 : ℝ≥0) < period := by exact_mod_cast positive
  apply (mul_le_mul_iff_right₀ nonzero).mp
  exact count.trans ((mul_le_mul_of_nonneg_left fits (by positivity)).trans_eq (by ring))

def family {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period) :
    List (Finset (Edge n)) := List.ofFn (cutAt A P positive)

theorem family_length {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period) :
    (family A P positive).length = n+1 := List.length_ofFn

theorem family_valid {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (demands : Set (Edge n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      ∃ j, P j s+period ≤ P j t) :
    ∀ X ∈ family A P positive, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X demands := by
  intro X member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  exact ⟨cutAt_edges A P positive i,cutAt_demands A P positive demands separated i⟩

theorem family_marginal {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (u v : Fin n) (allowance : ℝ≥0)
    (fits : ((∑ j : Fin k, (P j v-P j u) : ℕ) : ℝ≥0) ≤ (period : ℝ≥0)*allowance) :
    ((family A P positive).countP (fun X => decide ((u,v) ∈ X)) : ℝ≥0) ≤ 2*(n+1 : ℕ)*allowance := by
  have counts := count_get (family A P positive) (family_length A P positive) (fun X => (u,v) ∈ X)
  have same (i : Fin (n+1)) :
      (family A P positive).get (Fin.cast (family_length A P positive).symm i) = cutAt A P positive i := by
    simp only [family, List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg (cutAt A P positive) (Fin.ext rfl)
  simp only [same] at counts
  rw [← counts]
  exact marginal A P positive u v allowance fits

/-- Check the combined positive increment of the coordinates before building the cuts. -/
def checkedFamily {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ) (positive : 0 < period)
    (quota : Edge n → Nat) : Option (List (Finset (Edge n))) :=
  if ∀ e : Edge n, A[e.1.val][e.2.val] = true → (∑ j, (P j e.2-P j e.1)) ≤ quota e then
    some (family A P positive)
  else none

theorem checkedFamily_sound {n k period : ℕ} (A : Adjacency n) (P : Fin k → Fin n → ℕ)
    (positive : 0 < period) (quota : Edge n → Nat) (allowance : Edge n → ℝ≥0)
    (allowed : ∀ e ∈ graphEdges (graph A), (quota e : ℝ≥0) ≤ (period : ℝ≥0)*allowance e)
    (demands : Set (Edge n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period ≤ P j t)
    {cuts : List (Finset (Edge n))} (chosen : checkedFamily A P positive quota = some cuts) :
    cuts.length = n+1 ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X demands) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        2*(n+1 : ℕ)*allowance e := by
  unfold checkedFamily at chosen
  split at chosen
  · rename_i accepted
    obtain rfl := Option.some.inj chosen
    refine ⟨family_length A P positive,family_valid A P positive demands separated,?_⟩
    rintro ⟨u,v⟩ actual
    have count : ((∑ j : Fin k, (P j v-P j u) : Nat) : ℝ≥0) ≤ (quota (u,v) : ℝ≥0) := by
      exact_mod_cast accepted (u,v) ((mem_graphEdges (graph A) (u,v)).mp actual)
    exact family_marginal A P positive u v (allowance (u,v)) (count.trans (allowed (u,v) actual))
  · contradiction

end DirectedFlowCutGap.AlignedPotentialBandFamily
