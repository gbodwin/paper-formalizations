import OnlineReachabilityPreservers.LocalOrderExtremal

/-! The printed mean-width split can fail on a maximizer for the half-bridge benchmark. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- Three half-two-free simple rows have total mass at most twice
the vertex count plus one. Two distinct vertices common to all three
would use the same order in at least two rows. -/
theorem three_half_two_rows_mass_le {n : ℕ} (paths : Fin 3 → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (BeforeIn paths) 2) :
    (∑ i, (paths i).length) ≤ 2*n+1 := by
  let A := (paths 0).toFinset
  let B := (paths 1).toFinset
  let C := (paths 2).toFinset
  have triple : ((A∩B)∩C).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    simp only [A,B,C,mem_inter,List.mem_toFinset] at hx hy
    by_contra different
    have same (u v : Fin n)
        (u1 : u∈paths 1) (v1 : v∈paths 1) (u2 : u∈paths 2) (v2 : v∈paths 2)
        (apart : u≠v) (first : BeforeIn paths 0 u v) : False := by
      have second := (listBefore_total u1 v1 apart).resolve_left
        (fun parallel => no_parallel_list_steps free le_rfl (by decide : (0 : Fin 3)≠1) first parallel)
      have third := (listBefore_total u2 v2 apart).resolve_left
        (fun parallel => no_parallel_list_steps free le_rfl (by decide : (0 : Fin 3)≠2) first parallel)
      exact no_parallel_list_steps free le_rfl (by decide : (1 : Fin 3)≠2) second third
    exact (listBefore_total hx.1.1 hy.1.1 different).elim
      (same x y hx.1.2 hy.1.2 hx.2 hy.2 different)
      (same y x hy.1.2 hx.1.2 hy.2 hx.2 (fun eq => different eq.symm))
  have overlap : (A∩B) ∩ ((A∪B)∩C) = (A∩B)∩C := by
    ext v
    simp only [mem_inter,mem_union]
    tauto
  have countAB := card_union_add_card_inter A B
  have countC := card_union_add_card_inter (A∪B) C
  have countRepeated := card_union_add_card_inter (A∩B) ((A∪B)∩C)
  rw [overlap] at countRepeated
  have ground : ((A∪B)∪C).card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ ((A∪B)∪C)
  have repeated : ((A∩B)∪((A∪B)∩C)).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ ((A∩B)∪((A∪B)∩C))
  rw [Fin.sum_univ_three,← List.toFinset_card_of_nodup (simple 0),
    ← List.toFinset_card_of_nodup (simple 1),← List.toFinset_card_of_nodup (simple 2)]
  change A.card+B.card+C.card ≤ 2*n+1
  omega

/-- An exact half-four maximizer on four vertices and three distinct rows. -/
def extremalMeanSplitRows : Fin 3 → List (Fin 4) := ![[0,1,2,3],[2,1],[3,1,0]]

private theorem extremalMeanSplit_no_two :
    ∀ (x y : Fin 4) (a r : Fin 3), r≠a →
      BeforeIn extremalMeanSplitRows a x y → BeforeIn extremalMeanSplitRows r x y → False := by
  unfold BeforeIn
  decide +kernel

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 512 in
private theorem extremalMeanSplit_no_half_three :
    ∀ (x y z : Fin 4) (a b r : Fin 3), a≠b → r≠a → r≠b → b<r →
      BeforeIn extremalMeanSplitRows a x y → BeforeIn extremalMeanSplitRows b y z →
      BeforeIn extremalMeanSplitRows r x z → False := by
  unfold BeforeIn
  decide +kernel

/-- The starting system in fact excludes last-arc half bridges at every size. -/
theorem extremalMeanSplitRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (BeforeIn extremalMeanSplitRows) cutoff := by
  intro k _ bridge earlier
  have short := bridge_path_count_le bridge
  simp only [Fintype.card_fin] at short
  have limit : k≤1 := by omega
  interval_cases k
  · exact extremalMeanSplit_no_two (bridge.vertex 0) (bridge.vertex 1) (bridge.arc 0) bridge.river
      (bridge.river_ne_arc 0) (bridge.arcStep 0) bridge.riverStep
  · have different : bridge.arc 0≠bridge.arc 1 :=
      fun eq => (by decide : (0 : Fin 2)≠1) (bridge.distinctArcs eq)
    exact extremalMeanSplit_no_half_three (bridge.vertex 0) (bridge.vertex 1) (bridge.vertex 2)
      (bridge.arc 0) (bridge.arc 1) bridge.river different (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
      earlier (bridge.arcStep 0) (bridge.arcStep 1) bridge.riverStep

/-- The input attains mass nine, the maximum even among indexed simple rows.
All its rows are distinct and nonempty, so the literal half maximum is also nine. -/
theorem extremalMeanSplitRows_maximal {cutoff : ℕ} (two : 2≤cutoff) :
    Function.Injective extremalMeanSplitRows ∧
    (∀ i, (extremalMeanSplitRows i).Nodup ∧ extremalMeanSplitRows i≠[]) ∧
    HalfBridgeFree (BeforeIn extremalMeanSplitRows) cutoff ∧
    (∑ i, (extremalMeanSplitRows i).length)=9 ∧
    ∀ paths : Fin 3 → List (Fin 4), (∀ i, (paths i).Nodup) →
      HalfBridgeFree (BeforeIn paths) cutoff → (∑ i, (paths i).length) ≤ 9 := by
  refine ⟨?_,by decide +kernel,extremalMeanSplitRows_halfFree cutoff,by decide +kernel,?_⟩
  · have distinct : ∀ i j, extremalMeanSplitRows i = extremalMeanSplitRows j → i = j := by decide +kernel
    exact fun {_ _} equal => distinct _ _ equal
  · intro paths simple free
    exact three_half_two_rows_mass_le paths simple (fun _ bound => free (bound.trans two))

/-- Split vertex one into balanced parts, grouping its two incidences
on the first two rows and giving the third row the new copy four. -/
def extremalMeanSplitCopies : Fin 3 → List (Fin 5) := ![[0,1,2,3],[2,1],[3,4,0]]

private def extremalMeanSplitProject : Fin 5 → Fin 4 := ![0,1,2,3,1]

/-- Vertex one is the only vertex above the frozen mean degree (9/4).
The legal degree split has sizes two and one. The frozen (1/4)-mean
deletion rules have no eligible vertex or row before the split. -/
theorem extremalMeanSplitCopies_parameters :
    (∀ i, (extremalMeanSplitCopies i).map extremalMeanSplitProject = extremalMeanSplitRows i) ∧
    (∀ i, 9 ≤ 12*(extremalMeanSplitRows i).length) ∧
    (∀ v, 9 ≤ 16*(occurrences (fun i => (extremalMeanSplitRows i).toFinset) v).card) ∧
    (∀ v, 9 < 4*(occurrences (fun i => (extremalMeanSplitRows i).toFinset) v).card ↔ v=1) ∧
    (occurrences (fun i => (extremalMeanSplitCopies i).toFinset) 1).card=2 ∧
    (occurrences (fun i => (extremalMeanSplitCopies i).toFinset) 4).card=1 ∧
    (∀ v, 4*(occurrences (fun i => (extremalMeanSplitCopies i).toFinset) v).card ≤ 9) := by
  decide +kernel

/-- The legal degree split by itself preserves half-four exclusion. -/
theorem extremalMeanSplitCopies_halfFree : HalfBridgeFree (BeforeIn extremalMeanSplitCopies) 4 := by
  refine (extremalMeanSplitRows_halfFree 4).split_list_vertices_short le_rfl extremalMeanSplitProject ?_
  have step : ∀ (i : Fin 3) (x y : Fin 5), BeforeIn extremalMeanSplitCopies i x y →
      BeforeIn extremalMeanSplitRows i (extremalMeanSplitProject x) (extremalMeanSplitProject y) := by
    unfold BeforeIn
    decide +kernel
  exact fun {_ _ _} found => step _ _ _ found

/-- Replace the sole row longer than the frozen mean three by its
consecutive equal halves, in place in the arrival order. -/
def extremalMeanSplitPieces : Fin 4 → List (Fin 5) := ![[0,1],[2,3],[2,1],[3,4,0]]

/-- The midpoint step terminates with each row at or below the frozen mean. -/
theorem extremalMeanSplitPieces_parameters :
    (∀ i, 3 < (extremalMeanSplitCopies i).length ↔ i=0) ∧
    extremalMeanSplitPieces 0 = (extremalMeanSplitCopies 0).take 2 ∧
    extremalMeanSplitPieces 1 = (extremalMeanSplitCopies 0).drop 2 ∧
    extremalMeanSplitPieces 2 = extremalMeanSplitCopies 1 ∧
    extremalMeanSplitPieces 3 = extremalMeanSplitCopies 2 ∧
    (∀ i, (extremalMeanSplitPieces i).Nodup ∧ 2 ≤ (extremalMeanSplitPieces i).length ∧
      (extremalMeanSplitPieces i).length ≤ 3) ∧
    (∀ v, (occurrences (fun i => (extremalMeanSplitPieces i).toFinset) v).card =
      (occurrences (fun i => (extremalMeanSplitCopies i).toFinset) v).card) := by
  decide +kernel

/-- The prescribed split can introduce a half-four bridge on an exact
maximizer. The chain is (2 	o 3 	o 0 	o 1), with river (2 	o 1). -/
theorem extremalMeanSplitPieces_new_half_four :
    ∃ bridge : Bridge (BeforeIn extremalMeanSplitPieces) 2, bridge.arc (Fin.last 2) < bridge.river := by
  let vertices : Fin 4 → Fin 5 := ![2,3,0,1]
  let arcs : Fin 3 → Fin 4 := ![1,3,0]
  have distinctVertices : ∀ i j, vertices i = vertices j → i = j := by decide +kernel
  have distinctArcs : ∀ i j, arcs i = arcs j → i = j := by decide +kernel
  have riverNotArc : ∀ i, (2 : Fin 4)≠arcs i := by decide +kernel
  have river : BeforeIn extremalMeanSplitPieces 2 (vertices 0) (vertices (Fin.last 3)) := by
    unfold BeforeIn
    decide +kernel
  have chain : ∀ i, BeforeIn extremalMeanSplitPieces (arcs i) (vertices i.castSucc) (vertices i.succ) := by
    unfold BeforeIn
    decide +kernel
  refine ⟨⟨vertices,arcs,2,fun {_ _} => distinctVertices _ _,fun {_ _} => distinctArcs _ _,
    riverNotArc,river,chain⟩,?_⟩
  change (0 : Fin 4)<2
  decide +kernel


/-- Two opposite spanning rows and a singleton also attain the full benchmark. -/
def extremalSubsequenceRows : Fin 3 → List (Fin 4) := ![[0,1,2,3],[3,2,1,0],[1]]

/-- The full input is a maximizer, with distinct nonempty simple rows. -/
theorem extremalSubsequenceRows_maximal {cutoff : ℕ} (two : 2≤cutoff) :
    Function.Injective extremalSubsequenceRows ∧
      (∀ i, (extremalSubsequenceRows i).Nodup ∧ extremalSubsequenceRows i≠[]) ∧
      BridgeFree (BeforeIn extremalSubsequenceRows) cutoff ∧
      (∑ i, (extremalSubsequenceRows i).length)=9 ∧
      ∀ paths : Fin 3 → List (Fin 4), (∀ i, (paths i).Nodup) → BridgeFree (BeforeIn paths) cutoff →
        (∑ i, (paths i).length) ≤ 9 := by
  have different : ∀ i j, extremalSubsequenceRows i = extremalSubsequenceRows j → i = j := by decide +kernel
  refine ⟨fun {_ _} eq => different _ _ eq,by decide +kernel,?_,by decide +kernel,?_⟩
  · intro k _
    refine ⟨fun bridge => ?_⟩
    have short := bridge_path_count_le bridge
    simp only [Fintype.card_fin] at short
    have limit : k≤1 := by omega
    have active : ∀ (i : Fin 3) (x y : Fin 4), BeforeIn extremalSubsequenceRows i x y → i≠2 := by
      unfold BeforeIn
      decide +kernel
    interval_cases k
    · have noPair : ∀ (x y : Fin 4) (a r : Fin 3), r≠a →
          BeforeIn extremalSubsequenceRows a x y → BeforeIn extremalSubsequenceRows r x y → False := by
        unfold BeforeIn
        decide +kernel
      exact noPair (bridge.vertex 0) (bridge.vertex 1) (bridge.arc 0) bridge.river
        (bridge.river_ne_arc 0) (bridge.arcStep 0) bridge.riverStep
    · have noTriple : ∀ (a b r : Fin 3), a≠b → r≠a → r≠b → a≠2 → b≠2 → r≠2 → False := by decide +kernel
      exact noTriple (bridge.arc 0) (bridge.arc 1) bridge.river
        (fun eq => (by decide : (0 : Fin 2)≠1) (bridge.distinctArcs eq))
        (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
        (active _ _ _ (bridge.arcStep 0)) (active _ _ _ (bridge.arcStep 1)) (active _ _ _ bridge.riverStep)
  · intro paths simple free
    exact three_half_two_rows_mass_le paths simple (fun _ bound => free.halfFree (bound.trans two))

/-- In the same frozen budgets, the degree split can put the singleton on a new copy. -/
def extremalSubsequenceCopies : Fin 3 → List (Fin 5) := ![[0,1,2,3],[3,2,1,0],[4]]

/-- The degree split and the frozen lower tests permit this intermediate family. -/
theorem extremalSubsequenceCopies_parameters :
    (∀ i, (extremalSubsequenceCopies i).map extremalMeanSplitProject = extremalSubsequenceRows i) ∧
    (∀ i, 9 ≤ 12*(extremalSubsequenceRows i).length) ∧
    (∀ v, 9 ≤ 16*(occurrences (fun i => (extremalSubsequenceRows i).toFinset) v).card) ∧
    (∀ v, 9 < 4*(occurrences (fun i => (extremalSubsequenceRows i).toFinset) v).card ↔ v=1) ∧
    (occurrences (fun i => (extremalSubsequenceCopies i).toFinset) 1).card=2 ∧
    (occurrences (fun i => (extremalSubsequenceCopies i).toFinset) 4).card=1 ∧
    (∀ v, 4*(occurrences (fun i => (extremalSubsequenceCopies i).toFinset) v).card ≤ 9) := by
  decide +kernel

/-- At each cutoff the permitted degree split keeps full-bridge exclusion. -/
theorem extremalSubsequenceCopies_fullFree (cutoff : ℕ) :
    BridgeFree (BeforeIn extremalSubsequenceCopies) cutoff := by
  have large : 2≤max cutoff 2 := le_max_right _ _
  have original := (extremalSubsequenceRows_maximal large).2.2.1
  have step : ∀ (i : Fin 3) (x y : Fin 5), BeforeIn extremalSubsequenceCopies i x y →
      BeforeIn extremalSubsequenceRows i (extremalMeanSplitProject x) (extremalMeanSplitProject y) := by
    unfold BeforeIn
    decide +kernel
  have copied := original.split_list_vertices_any extremalMeanSplitProject (fun {_ _ _} found => step _ _ _ found)
  exact fun _ within => copied (within.trans (le_max_left _ _))

/-- This version uses disjoint subsequences on the reverse row. -/
def extremalSubsequencePieces : Fin 5 → List (Fin 5) := ![[0,1],[2,3],[3,0],[2,1],[4]]

/-- Both path splits are balanced, disjoint, and cover the original rows.
The reverse row's two pieces need the subsequence interpretation of subpath. -/
theorem extremalSubsequencePieces_parameters :
    (∀ i, 3 < (extremalSubsequenceCopies i).length ↔ i≠2) ∧
    extremalSubsequencePieces 0 = (extremalSubsequenceCopies 0).take 2 ∧
    extremalSubsequencePieces 1 = (extremalSubsequenceCopies 0).drop 2 ∧
    (extremalSubsequencePieces 2).Sublist (extremalSubsequenceCopies 1) ∧
    (extremalSubsequencePieces 3).Sublist (extremalSubsequenceCopies 1) ∧
    Disjoint (extremalSubsequencePieces 2).toFinset (extremalSubsequencePieces 3).toFinset ∧
    (extremalSubsequencePieces 2).toFinset ∪ (extremalSubsequencePieces 3).toFinset =
      (extremalSubsequenceCopies 1).toFinset ∧
    (∀ i : Fin 4, (extremalSubsequencePieces i.castSucc).length=2) ∧
    extremalSubsequencePieces 4=extremalSubsequenceCopies 2 := by
  decide +kernel

/-- With disjoint subsequences, the printed path split also fails on a
full-bridge-free maximizer. The copied output contains the earlier four-row example. -/
theorem extremalSubsequencePieces_new_full_four : Nonempty (Bridge (BeforeIn extremalSubsequencePieces) 2) := by
  let lift : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  have same : ∀ i x y, BeforeIn splitExampleAfter i x y →
      BeforeIn extremalSubsequencePieces (lift i) (lift x) (lift y) := by
    unfold BeforeIn
    decide +kernel
  obtain ⟨bridge,_⟩ := splitExample_creates_half_four
  let tagged := bridge.mapVertices (after := fun i x y => BeforeIn extremalSubsequencePieces (lift i) x y)
    lift lift.injective same
  exact ⟨tagged.mapPaths lift lift.injective (fun _ _ _ h => h)⟩

end OnlineReachabilityPreservers.SourceAudit
