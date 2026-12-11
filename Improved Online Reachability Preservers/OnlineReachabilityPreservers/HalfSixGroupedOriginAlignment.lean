import Mathlib.Combinatorics.SimpleGraph.Acyclic
import OnlineReachabilityPreservers.HalfSixGroupedRankCharge

namespace OnlineReachabilityPreservers

open SimpleGraph

section WalkWeights

variable {V A : Type*} {G : SimpleGraph V} [AddGroup A]

/-- Sum the prescribed oriented edge weights along a walk. -/
def phaseWalkWeight (weight : G.Dart → A) {u v : V} : G.Walk u v → A
  | .nil => 0
  | .cons' i j _ edge tail => weight ⟨(i,j),edge⟩ + phaseWalkWeight weight tail

@[simp] theorem phaseWalkWeight_nil (weight : G.Dart → A) (u : V) :
    phaseWalkWeight weight (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem phaseWalkWeight_cons (weight : G.Dart → A) {u v w : V}
    (edge : G.Adj u v) (tail : G.Walk v w) :
    phaseWalkWeight weight (.cons edge tail) =
      weight ⟨(u,v),edge⟩ + phaseWalkWeight weight tail := rfl

theorem phaseWalkWeight_append (weight : G.Dart → A) {u v w : V}
    (first : G.Walk u v) (second : G.Walk v w) :
    phaseWalkWeight weight (first.append second) =
      phaseWalkWeight weight first + phaseWalkWeight weight second := by
  induction first with
  | nil => simp
  | cons e tail ih => simp [ih,add_assoc]

@[simp] theorem phaseWalkWeight_copy (weight : G.Dart → A) {u u' v v' : V}
    (walk : G.Walk u v) (hu : u = u') (hv : v = v') :
    phaseWalkWeight weight (walk.copy hu hv) = phaseWalkWeight weight walk := by
  subst u'
  subst v'
  rfl

/-- Closed-walk cancellation makes the total weight independent of
the walk chosen between two given endpoints. -/
theorem phaseWalkWeight_eq_of_closed_zero (weight : G.Dart → A)
    (closed : ∀ u (walk : G.Walk u u), phaseWalkWeight weight walk = 0)
    {u v : V} (first second : G.Walk u v) :
    phaseWalkWeight weight first = phaseWalkWeight weight second := by
  apply add_right_cancel (b := phaseWalkWeight weight second.reverse)
  rw [← phaseWalkWeight_append,← phaseWalkWeight_append,closed,closed]

/-- Edge weights admit compatible vertex origins exactly when every
closed walk has weight zero. Each component may choose its own origin. -/
theorem exists_phase_origin_iff_closed_walk_weight_zero (weight : G.Dart → A) :
    (∃ origin : V → A, ∀ edge : G.Dart, origin edge.fst + weight edge = origin edge.snd) ↔
      ∀ u (walk : G.Walk u u), phaseWalkWeight weight walk = 0 := by
  constructor
  · rintro ⟨origin,step⟩
    have telescope {u v : V} (walk : G.Walk u v) :
        origin u + phaseWalkWeight weight walk = origin v := by
      induction walk with
      | nil => simp
      | @cons u v w edge tail ih =>
        rw [phaseWalkWeight_cons,← add_assoc,step ⟨(u,v),edge⟩]
        exact ih
    intro u walk
    exact add_left_cancel ((telescope walk).trans (add_zero (origin u)).symm)
  · intro closed
    classical
    have chooseRoot (c : G.ConnectedComponent) : ∃ u, G.connectedComponentMk u = c :=
      c.ind (fun u => ⟨u,rfl⟩)
    let root (c : G.ConnectedComponent) := (chooseRoot c).choose
    have reach (u : V) : G.Reachable (root (G.connectedComponentMk u)) u :=
      ConnectedComponent.exact (chooseRoot (G.connectedComponentMk u)).choose_spec
    let walk (u : V) : G.Walk (root (G.connectedComponentMk u)) u := Classical.choice (reach u)
    refine ⟨fun u => phaseWalkWeight weight (walk u),?_⟩
    intro edge
    have origins : root (G.connectedComponentMk edge.fst) =
        root (G.connectedComponentMk edge.snd) :=
      congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj edge.adj)
    let tail := ((walk edge.fst).copy origins rfl).append edge.adj.toWalk
    have same := phaseWalkWeight_eq_of_closed_zero weight closed tail (walk edge.snd)
    rwa [phaseWalkWeight_append,phaseWalkWeight_copy,phaseWalkWeight_cons,phaseWalkWeight_nil,add_zero] at same

/-- On a forest, opposite edge weights suffice to assign origins.
The root-to-vertex paths differ by one edge at any adjacent pair. -/
theorem exists_phase_origin_of_acyclic (weight : G.Dart → A) (acyclic : G.IsAcyclic)
    (skew : ∀ edge, weight edge.symm = -weight edge) :
    ∃ origin : V → A, ∀ edge : G.Dart, origin edge.fst + weight edge = origin edge.snd := by
  classical
  have chooseRoot (c : G.ConnectedComponent) : ∃ u, G.connectedComponentMk u = c :=
    c.ind (fun u => ⟨u,rfl⟩)
  let root (c : G.ConnectedComponent) := (chooseRoot c).choose
  have reach (u : V) : G.Reachable (root (G.connectedComponentMk u)) u :=
    ConnectedComponent.exact (chooseRoot (G.connectedComponentMk u)).choose_spec
  let path (u : V) : G.Walk (root (G.connectedComponentMk u)) u := (reach u).exists_isPath.choose
  have valid (u : V) : (path u).IsPath := (reach u).exists_isPath.choose_spec
  refine ⟨fun u => phaseWalkWeight weight (path u),?_⟩
  intro edge
  have origins : root (G.connectedComponentMk edge.fst) =
      root (G.connectedComponentMk edge.snd) :=
    congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj edge.adj)
  let first := (path edge.fst).copy origins rfl
  let second := path edge.snd
  have firstValid : first.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr (valid _)
  by_cases onSecond : edge.fst ∈ second.support
  · have eq := acyclic.path_concat firstValid (valid edge.snd) edge.adj onSecond
    change phaseWalkWeight weight (path edge.fst)+weight edge = phaseWalkWeight weight (path edge.snd)
    rw [eq,SimpleGraph.Walk.concat_eq_append,phaseWalkWeight_append,phaseWalkWeight_cons,phaseWalkWeight_nil,add_zero]
    change _ = phaseWalkWeight weight ((path edge.fst).copy origins rfl)+_
    rw [phaseWalkWeight_copy]
  · have onFirst := acyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      firstValid (valid edge.snd) edge.adj onSecond
    have eq := acyclic.path_concat (valid edge.snd) firstValid edge.adj.symm onFirst
    have backwards := congrArg (phaseWalkWeight weight) eq
    change phaseWalkWeight weight ((path edge.fst).copy origins rfl) = _ at backwards
    rw [phaseWalkWeight_copy,SimpleGraph.Walk.concat_eq_append,phaseWalkWeight_append,
      phaseWalkWeight_cons,phaseWalkWeight_nil,add_zero] at backwards
    change phaseWalkWeight weight (path edge.fst) = phaseWalkWeight weight second+weight edge.symm at backwards
    change phaseWalkWeight weight (path edge.fst)+weight edge = phaseWalkWeight weight (path edge.snd)
    rw [backwards,skew,add_assoc,neg_add_cancel,add_zero]

end WalkWeights

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

def halfSixStartResidue {L : ℕ} [NeZero L] (rank : ℕ) : Fin L :=
  ⟨rank%L,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩

/-- An oriented edge records the required difference of origins for
each opposite pair within a group. A row pair can carry all its
comparisons on one edge when they ask for the same difference. -/
structure HalfSixGroupOriginData {n r c : ℕ} (rows : Fin r → List (Fin n))
    (group : Fin r → Fin c) (L : ℕ) [NeZero L] where
  graph : SimpleGraph (Fin r)
  weight : graph.Dart → Fin L
  edgeMatches : ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    ∃ edge : graph.Adj i j,
      weight ⟨(i,j),edge⟩ =
        halfSixStartResidue ((rows i).idxOf x)-halfSixStartResidue ((rows j).idxOf y)
  clippedSpans : ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    min L ((rows i).idxOf y-(rows i).idxOf x) = min L ((rows j).idxOf x-(rows j).idxOf y)

theorem HalfSixGroupOriginData.aligned_of_origin {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c} (data : HalfSixGroupOriginData rows group L)
    (fixed : Fin r → Fin L)
    (origin : ∀ edge : data.graph.Dart, fixed edge.fst+data.weight edge = fixed edge.snd) :
    HalfSixGroupedOppositeStartsAligned rows fixed group := by
  intro i j x y paired
  obtain ⟨edge,matching⟩ := data.edgeMatches i j x y paired
  let a : Fin L := halfSixStartResidue ((rows i).idxOf x)
  let b : Fin L := halfSixStartResidue ((rows j).idxOf y)
  have step : fixed i+(a-b) = fixed j := by
    have works := origin ⟨(i,j),edge⟩
    rw [matching] at works
    exact works
  have residues : a+fixed i = b+fixed j := by
    rw [← step]
    abel
  exact ⟨by
    have values := congrArg Fin.val residues
    simpa only [a,b,halfSixStartResidue,Fin.val_add,Nat.mod_add_mod] using values,
    data.clippedSpans i j x y paired⟩

/-- Vanishing sums of the required differences around closed walks
are sufficient for choosing compatible origins within the groups. -/
theorem HalfSixGroupOriginData.exists_aligned_of_closed_walk_zero {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c} (data : HalfSixGroupOriginData rows group L)
    (closed : ∀ u (walk : data.graph.Walk u u), phaseWalkWeight data.weight walk = 0) :
    ∃ fixed : Fin r → Fin L, HalfSixGroupedOppositeStartsAligned rows fixed group := by
  obtain ⟨fixed,origin⟩ := (exists_phase_origin_iff_closed_walk_weight_zero data.weight).mpr closed
  exact ⟨fixed,data.aligned_of_origin fixed origin⟩

/-- On a forest there are no cycle-balance constraints. Opposite
orientations of each edge must still require opposite differences. -/
theorem HalfSixGroupOriginData.exists_aligned_of_acyclic {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c} (data : HalfSixGroupOriginData rows group L)
    (acyclic : data.graph.IsAcyclic) (skew : ∀ edge, data.weight edge.symm = -data.weight edge) :
    ∃ fixed : Fin r → Fin L, HalfSixGroupedOppositeStartsAligned rows fixed group := by
  obtain ⟨fixed,origin⟩ := exists_phase_origin_of_acyclic data.weight acyclic skew
  exact ⟨fixed,data.aligned_of_origin fixed origin⟩

/-- When the same-group comparisons align, the rounded bound uses
only the corners and the opposite pairs between different groups. -/
theorem regularization_list_output_average_half_six_of_aligned_group_origins
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (group : Fin r → Fin c)
    (aligned : ∃ fixed : Fin r → Fin L, HalfSixGroupedOppositeStartsAligned rows fixed group)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let fees := L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
        ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1)
      L*(L*M)+retention*(halfSixCrossGroupRankPairDebit rows group L+L*fees) ≤ retention*(L*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨fixed,alignment⟩ := aligned
  apply regularization_list_output_average_half_six_of_grouped_rank_charge
    rows simple half positive fixed group rowSupport width degree
  dsimp only [halfSixGroupedRankRoundedDebit]
  rw [halfSixGroupedRankPairDebit_eq_cross_group_of_alignment rows fixed group positive alignment]
  exact debit

theorem translatedStartResidues_eq_of_origin_difference {L : ℕ} [NeZero L]
    {a b : ℕ} {u v : Fin L} (step : u+(halfSixStartResidue a-halfSixStartResidue b) = v) :
    (a+u.val)%L = (b+v.val)%L := by
  have residues : halfSixStartResidue a+u = halfSixStartResidue b+v := by
    rw [← step]
    abel
  have values := congrArg Fin.val residues
  simpa only [halfSixStartResidue,Fin.val_add,Nat.mod_add_mod] using values

end OnlineReachabilityPreservers
