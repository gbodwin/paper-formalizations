import OnlineReachabilityPreservers.ExtremalMeanSplitAudit
import OnlineReachabilityPreservers.LocalFrozenCleaning

/-! On this maximizer the mean-width procedure in Lemma 23 fails
regardless of the balanced vertex split or the order of the four
resulting paths. The starting family already meets the lemma's bounds. -/

namespace OnlineReachabilityPreservers.SourceAudit.MaximalSplit
open Finset

def start : Fin 3 → List (Fin 7) := ![[0,1,2,3,4,5],[6,3,2,1],[5,4,1,0,6]]

set_option maxHeartbeats 2000000 in
private theorem no_two :
    ∀ (x y : Fin 7) (a r : Fin 3), r≠a →
      BeforeIn start a x y → BeforeIn start r x y → False := by
  unfold BeforeIn
  decide +kernel

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
private theorem no_half_three :
    ∀ (x y z : Fin 7) (a b r : Fin 3), a≠b → r≠a → r≠b → b<r →
      BeforeIn start a x y → BeforeIn start b y z →
      BeforeIn start r x z → False := by
  unfold BeforeIn
  decide +kernel

/-- The starting system in fact excludes last-arc half bridges at every size. -/
theorem start_halfFree (cutoff : ℕ) :
    HalfBridgeFree (BeforeIn start) cutoff := by
  intro k _ bridge earlier
  have short := bridge_path_count_le bridge
  simp only [Fintype.card_fin] at short
  have limit : k≤1 := by omega
  interval_cases k
  · exact no_two (bridge.vertex 0) (bridge.vertex 1) (bridge.arc 0) bridge.river
      (bridge.river_ne_arc 0) (bridge.arcStep 0) bridge.riverStep
  · have different : bridge.arc 0≠bridge.arc 1 :=
      fun eq => (by decide : (0 : Fin 2)≠1) (bridge.distinctArcs eq)
    exact no_half_three (bridge.vertex 0) (bridge.vertex 1) (bridge.vertex 2)
      (bridge.arc 0) (bridge.arc 1) bridge.river different (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
      earlier (bridge.arcStep 0) (bridge.arcStep 1) bridge.riverStep

/-- The input attains mass fifteen, the maximum even among indexed simple rows.
All its rows are distinct and nonempty, so the literal half maximum is also fifteen. -/
theorem start_maximal {cutoff : ℕ} (two : 2≤cutoff) :
    Function.Injective start ∧
    (∀ i, (start i).Nodup ∧ start i≠[]) ∧
    HalfBridgeFree (BeforeIn start) cutoff ∧
    (∑ i, (start i).length)=15 ∧
    ∀ paths : Fin 3 → List (Fin 7), (∀ i, (paths i).Nodup) →
      HalfBridgeFree (BeforeIn paths) cutoff → (∑ i, (paths i).length) ≤ 15 := by
  refine ⟨?_,by decide +kernel,start_halfFree cutoff,by decide +kernel,?_⟩
  · have distinct : ∀ i j, start i = start j → i = j := by decide +kernel
    exact fun {_ _} equal => distinct _ _ equal
  · intro paths simple free
    exact three_half_two_rows_mass_le paths simple (fun _ bound => free (bound.trans two))

/-- The means are 15/7 and 5. The only overfull vertex is 1 and
the only overlong row is 0. No initial deletion is possible. -/
theorem start_parameters :
    frozenListCaps 7 3 15 start ∧
    (∀ v, (occurrences (fun i => (start i).toFinset) v).card =
      if v = 1 then 3 else 2) ∧
    (∀ i, (start i).length = (![6,4,5] : Fin 3 → ℕ) i) := by
  have degrees : ∀ v, (occurrences (fun i => (start i).toFinset) v).card =
      if v = 1 then 3 else 2 := by decide +kernel
  have lengths : ∀ i, (start i).length = (![6,4,5] : Fin 3 → ℕ) i := by decide +kernel
  refine ⟨⟨?_,?_⟩,degrees,lengths⟩
  · intro v
    rw [degrees]
    split <;> norm_num
  · intro i
    rw [lengths]
    fin_cases i <;> norm_num

/-- Up to naming the copies, a balanced split is determined by the
one row using the singleton copy 7. The other two rows use copy 1. -/
def copies (single : Fin 3) (i : Fin 3) : List (Fin 8) :=
  (start i).map fun x => if x = 1 ∧ i = single then 7 else x.castSucc

private def project : Fin 8 → Fin 7 := ![0,1,2,3,4,5,6,1]

theorem copies_parameters (single : Fin 3) :
    (∀ i, (copies single i).map project = start i) ∧
    (∀ v, (occurrences (fun i => (copies single i).toFinset) v).card =
      if v = 7 then 1 else 2) ∧
    (∀ i, (copies single i).length = (start i).length) := by
  fin_cases single <;> decide +kernel

theorem copies_halfFree (single : Fin 3) : HalfBridgeFree (BeforeIn (copies single)) 4 := by
  refine (start_halfFree 4).split_list_vertices_short le_rfl project ?_
  have step : ∀ (s i : Fin 3) (x y : Fin 8), BeforeIn (copies s) i x y →
      BeforeIn start i (project x) (project y) := by
    unfold BeforeIn
    decide +kernel
  exact fun {_ _ _} found => step single _ _ _ found

def pieces (s : Fin 3) : Fin 4 → List (Fin 8) :=
  ![(copies s 0).take 3,(copies s 0).drop 3,copies s 1,copies s 2]

theorem pieces_parameters (s : Fin 3) :
    (∀ i, (pieces s i).Nodup ∧ (pieces s i).length = (![3,3,4,5] : Fin 4 → ℕ) i) ∧
    (∑ i, (pieces s i).length) = 15 := by
  fin_cases s <;> decide +kernel

/-- Avoiding a half bridge on 0 → 6 → 2 requires the left piece before row B. -/
private def triangle (s : Fin 3) : Bridge (BeforeIn (pieces s)) 1 := by
  let vertex : Fin 3 → Fin 8 := ![0,6,2]
  let arc : Fin 2 → Fin 4 := ![3,2]
  have corners : ∀ i j, vertex i = vertex j → i = j := by decide +kernel
  have labels : ∀ i j, arc i = arc j → i = j := by decide +kernel
  refine ⟨vertex,arc,0,fun {_ _} => corners _ _,fun {_ _} => labels _ _,by decide +kernel,?_,?_⟩
  · unfold BeforeIn
    fin_cases s <;> decide +kernel
  · unfold BeforeIn
    fin_cases s <;> decide +kernel

/-- Avoiding a half bridge on 3 → 4 → 0 → 2 requires row B before the left piece. -/
private def square (s : Fin 3) : Bridge (BeforeIn (pieces s)) 2 := by
  let vertex : Fin 4 → Fin 8 := ![3,4,0,2]
  let arc : Fin 3 → Fin 4 := ![1,3,0]
  have corners : ∀ i j, vertex i = vertex j → i = j := by decide +kernel
  have labels : ∀ i j, arc i = arc j → i = j := by decide +kernel
  refine ⟨vertex,arc,2,fun {_ _} => corners _ _,fun {_ _} => labels _ _,by decide +kernel,?_,?_⟩
  · unfold BeforeIn
    fin_cases s <;> decide +kernel
  · unfold BeforeIn
    fin_cases s <;> decide +kernel

/-- All three balanced vertex splits and all arrival orders fail.
This concerns the printed procedure, not the existence conclusion. -/
theorem no_reordering (s : Fin 3) (order : Fin 4 ≃ Fin 4) :
    ¬ HalfBridgeFree (BeforeIn (fun i => pieces s (order i))) 4 := by
  intro free
  have move (i : Fin 4) (u v : Fin 8) (step : BeforeIn (pieces s) i u v) :
      BeforeIn (fun j => pieces s (order j)) (order.symm i) u v := by
    simpa only [BeforeIn,Equiv.apply_symm_apply] using step
  have separate : order.symm 0 ≠ order.symm 2 := fun same =>
    (by decide : (0 : Fin 4) ≠ 2) (order.symm.injective same)
  rcases lt_or_gt_of_ne separate with left | right
  · exact free (k := 2) (by decide)
      ((square s).mapPaths order.symm order.symm.injective move) left
  · exact free (k := 1) (by decide)
      ((triangle s).mapPaths order.symm order.symm.injective move) right

end OnlineReachabilityPreservers.SourceAudit.MaximalSplit
