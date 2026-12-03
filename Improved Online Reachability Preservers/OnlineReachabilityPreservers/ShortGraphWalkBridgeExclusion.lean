import Mathlib.Combinatorics.SimpleGraph.Girth
import OnlineReachabilityPreservers.IntersectionOrder
import OnlineReachabilityPreservers.SplitAudit

/-! Short graph paths with exclusive ownership of directed edges have
no bridges when the underlying graph has sufficiently large girth. -/

namespace OnlineReachabilityPreservers

open SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- An ordered comparison along a walk's support has a forward subwalk
with those endpoints. -/
theorem exists_graph_walk_segment_of_before {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b x y : V} (w : G.Walk a b) (ordered : Before (fun _ : Unit => w.support) () x y) :
    ∃ segment : G.Walk x y, segment.IsSubwalk w := by
  let initial := w.takeUntil y ordered.2.1
  have idx : w.support.idxOf x ≤ initial.length := by
    rw [Walk.length_takeUntil]
    exact ordered.2.2.le
  have on : x ∈ initial.support := by
    have member := initial.getVert_mem_support (w.support.idxOf x)
    rw [Walk.getVert_takeUntil ordered.2.1 idx, w.getVert_support_idxOf ordered.1] at member
    exact member
  exact ⟨initial.dropUntil x on, (initial.isSubwalk_dropUntil on).trans (w.isSubwalk_takeUntil ordered.2.1)⟩

private theorem exists_concatenated_walk {V : Type*} {G : SimpleGraph V} {m L : ℕ}
    (point : Fin (m + 1) → V)
    (legs : ∀ i : Fin m, G.Walk (point i.castSucc) (point i.succ))
    (short : ∀ i, (legs i).length ≤ L) :
    ∃ walk : G.Walk (point 0) (point (Fin.last m)),
      walk.length ≤ m * L ∧ ∀ d ∈ walk.darts, ∃ i, d ∈ (legs i).darts := by
  induction m with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
    simp
  | succ m ih =>
    let tailPoint (i : Fin (m + 1)) := point i.succ
    let tailLegs (i : Fin m) : G.Walk (tailPoint i.castSucc) (tailPoint i.succ) :=
      legs i.succ
    have tailShort (i : Fin m) : (tailLegs i).length ≤ L := by simpa [tailLegs] using short i.succ
    obtain ⟨tail, tailBound, tailDarts⟩ := ih tailPoint tailLegs tailShort
    let joined := (legs 0).append tail
    have bound : joined.length ≤ (m + 1) * L := by
      have first := short 0
      simp only [joined, Walk.length_append, Nat.add_mul, one_mul]
      omega
    refine ⟨joined, bound, ?_⟩
    intro d on
    change d ∈ ((legs 0).append tail).darts at on
    rw [Walk.darts_append, List.mem_append] at on
    rcases on with first | later
    · exact ⟨0, first⟩
    · obtain ⟨i, membership⟩ := tailDarts _ later
      exact ⟨i.succ, by simpa [tailLegs] using membership⟩

private theorem short_walk_contains_short_path_darts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (path walk : G.Walk x y) (simple : path.IsPath)
    (short : ((path.length + walk.length : ℕ) : ℕ∞) < G.egirth) :
    path.darts ⊆ walk.darts := by
  have same : path = walk.bypass := by
    by_contra different
    obtain ⟨_, _, _, cycle, isCycle, len⟩ :=
      simple.exists_isCycle_length_le_add_of_ne walk.bypass_isPath different
    have max : cycle.length ≤ path.length + walk.length :=
      len.trans (Nat.add_le_add_left walk.length_bypass_le_length _)
    exact (not_le_of_gt short) (isCycle.egirth_le_length.trans (ENat.natCast_le_natCast.mpr max))
  rw [same]
  exact walk.darts_bypass_subset_darts

/-- Ordered comparisons that follow short paths in a high-girth graph
are full-bridge-free if each directed edge belongs to at most one row. -/
theorem bridgeFree_of_short_owned_graph_paths {I V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {rows : I → List V} {L cutoff : ℕ} (owns : I → G.Dart → Prop)
    (unique : ∀ ⦃i j d⦄, owns i d → owns j d → i = j)
    (steps : ∀ ⦃i x y⦄, Before rows i x y →
      ∃ walk : G.Walk x y, walk.IsPath ∧ walk.length ≤ L ∧ ∀ d ∈ walk.darts, owns i d)
    (girth : ((cutoff * L : ℕ) : ℕ∞) < G.egirth) : BridgeFree (Before rows) cutoff := by
  intro k small
  refine ⟨fun bridge => ?_⟩
  obtain ⟨river, riverPath, riverLength, riverDarts⟩ := steps bridge.riverStep
  have choices (i : Fin (k + 1)) := steps (bridge.arcStep i)
  choose leg _ legLength legDarts using choices
  obtain ⟨walk, walkLength, walkDarts⟩ := exists_concatenated_walk bridge.vertex leg legLength
  have max : river.length + walk.length ≤ cutoff * L := calc
    _ ≤ L + (k + 1) * L := Nat.add_le_add riverLength walkLength
    _ = (k + 2) * L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ small
  have included := short_walk_contains_short_path_darts river walk riverPath
    ((ENat.natCast_le_natCast.mpr max).trans_lt girth)
  have nonempty : river.darts ≠ [] := by
    intro empty
    have noSteps : river.Nil := by simpa using empty
    have equal : (0 : Fin (k + 2)) = Fin.last (k + 1) :=
      bridge.distinctVertices noSteps.eq
    have impossible := congrArg Fin.val equal
    simp at impossible
  obtain ⟨d, on⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨i, found⟩ := walkDarts d (included on)
  exact bridge.river_ne_arc i (unique (riverDarts d on) (legDarts i d found))


end OnlineReachabilityPreservers
