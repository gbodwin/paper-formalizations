import OnlineReachabilityPreservers.SplitBridgeSample
import OnlineReachabilityPreservers.HalfFiveProjection
import OnlineReachabilityPreservers.HalfSixMixedCorners

/-! When all smaller cutoffs are safe, the profile test uses a single power. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k r : ℕ} {rows : Fin p → List (Fin n)} {half : Bool}

theorem splitSets_exact (ss : ∀ i, (rows i).Nodup)
    (safe : ∀ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) →
      ∀ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ),
        localOrderAdmissible half (k-1) (listRegularizedPaths (restrictListPaths kept A B) D L)) :
    ∀ e ∈ splitSets half k rows, e.card = 2*k := by
  classical
  intro e he
  obtain ⟨kept,sub,A,B,D,L,d,limit,b,early,rfl⟩ := (mem_filter.mp he).2
  rw [footprint_card b _ (sourceCell_one (fun i => (sub i).nodup (ss i)))]
  by_cases small : d+2 ≤ k-1
  · have prev := safe kept sub A B D L
    cases half
    · exact ((prev small).false b).elim
    exact (prev small b (early rfl)).elim
  omega

theorem splitProfile_iff (size : ∀ e ∈ splitSets half k rows, e.card = 2*k) :
    splitProfileSmall half k r rows ↔
      2*(splitSets half k rows).card ≤ r^(2*k-1)*(∑ i, (rows i).length) := by
  unfold splitProfileSmall
  have eq : (∑ e ∈ splitSets half k rows, r^(2*k-e.card)) = (splitSets half k rows).card := by
    exact (sum_congr (s₂ := splitSets half k rows) (g := fun _ => 1) rfl
      (fun e he => by simp [size e he])).trans (by simp)
  rw [eq]

set_option maxHeartbeats 600000 in
theorem splitSets_half_six (ss : ∀ i, (rows i).Nodup) (one : LinearRows rows)
    (free : HalfBridgeFree (Before rows) 6) :
    ∀ e ∈ splitSets true 6 rows, e.card = 12 := by
  apply splitSets_exact ss
  intro kept sub A B D L
  have nd (i) := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before kept) 5 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (k := 5) (half := true)
      ss sub (show HalfBridgeFree (Before rows) 5 from fun _ h => free (by omega))
  have lin : LinearRows kept := fun {_ _ _ _} ne a b c d =>
    one ne ((sub _).subset a) ((sub _).subset b) ((sub _).subset c) ((sub _).subset d)
  change HalfBridgeFree (Before (listRegularizedPaths (restrictListPaths kept A B) D L)) 5
  have final := listRegularizedPaths_halfFree_five_of_unique_intersections (paths := restrictListPaths kept A B)
    (fun i => restrictListPath_nodup (nd i.val) A) (restrictListPaths_halfFree nd ok A B)
    (fun {_ _ _ _} => restrictListPaths_unique (paths := kept) (fun {_ _ _ _} ne => lin ne) A B) D L
  exact final

theorem splitSets_full_eight (ss : ∀ i, (rows i).Nodup) (one : LinearRows rows)
    (free : BridgeFree (Before rows) 8) (safe : NoDirectedComparisonTriangle rows) :
    ∀ e ∈ splitSets false 8 rows, e.card = 16 := by
  apply splitSets_exact ss
  intro kept sub A B D L
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before kept) 7 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (k := 7) (half := false)
      ss sub (show BridgeFree (Before rows) 7 from fun _ h => free (by omega))
  have lin : LinearRows kept := fun {_ _ _ _} ne a b c d =>
    one ne ((sub _).subset a) ((sub _).subset b) ((sub _).subset c) ((sub _).subset d)
  have tri : NoDirectedComparisonTriangle (restrictListPaths kept A B) :=
    safe.of_projection (copies := restrictListPaths kept A B) Subtype.val Subtype.val
      (fun {i _ _} h => listBefore_of_sublist (ss i.val) (sub i.val)
        (restrictListPaths_step (paths := kept) (A := A) (B := B) (i := i) (nd i.val) h))
  exact listRegularizedPaths_fullFree_of_no_short_otherRowWalk (restrictListPaths kept A B)
    (fun i => restrictListPath_nodup (nd i.val) A)
    (tri.noWalkSeven (fun {_ _ _ _} => restrictListPaths_unique (paths := kept)
      (fun {_ _ _ _} ne => lin ne) A B) (restrictListPaths_fullFree nd ok A B)) D L

end OnlineReachabilityPreservers.IncidenceSample
