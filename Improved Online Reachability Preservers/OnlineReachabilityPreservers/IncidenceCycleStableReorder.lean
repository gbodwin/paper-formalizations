import OnlineReachabilityPreservers.MarkedCyclePairCleaning

/-! Regroup rows by components of short incidence cycles while preserving bridge exclusion. -/

namespace OnlineReachabilityPreservers

open SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- The labels on every short incidence cycle belong to one group. -/
def IncidenceCycleGroups {I V C : Type*} (paths : I → List V)
    (group : V → C) (k : ℕ) : Prop :=
  ∀ {root : I ⊕ V} {walk : (pathIncidenceGraph paths).Walk root root},
    walk.IsCycle → walk.length ≤ 2*k →
    ∀ x y, Sum.inr x ∈ walk.support → Sum.inr y ∈ walk.support → group x = group y

private theorem incidenceGraph_eq_of_members {I V : Type*}
    {paths ordered : I → List V} (members : ∀ i x, x ∈ ordered i ↔ x ∈ paths i) :
    pathIncidenceGraph ordered = pathIncidenceGraph paths := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  rcases a with i | x <;> rcases b with j | y
  · exact Iff.rfl
  · exact members i y
  · exact members j x
  · exact Iff.rfl

/-- Row orders may change between different label groups when every
incidence cycle through the cutoff stays in a single group. -/
theorem localOrderAdmissible_of_incidence_cycle_group_reorder
    {I V C : Type*} [LinearOrder I] [DecidableEq V]
    {paths ordered : I → List V} {k : ℕ} {half : Bool}
    (group : V → C)
    (members : ∀ i x, x ∈ ordered i ↔ x ∈ paths i)
    (within : ∀ ⦃i x y⦄, group x = group y → Before ordered i x y → Before paths i x y)
    (clusters : IncidenceCycleGroups paths group k)
    (free : localOrderAdmissible half k paths) :
    localOrderAdmissible half k ordered := by
  have clustered : IncidenceCycleGroups ordered group k := by
    unfold IncidenceCycleGroups at *
    rw [incidenceGraph_eq_of_members members]
    exact clusters
  have same {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before ordered) d) (i j : Fin (d+2)) :
      group (b.vertex i) = group (b.vertex j) := by
    obtain ⟨walk, cycle, length, vertices, _, _⟩ := b.exists_incidence_cycle
    exact clustered cycle (length.trans_le (Nat.mul_le_mul_left 2 fit)) _ _ (vertices i) (vertices j)
  let lift {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before ordered) d) : Bridge (Before paths) d :=
    ⟨b.vertex, b.arc, b.river, b.distinctVertices, b.distinctArcs, b.river_ne_arc,
      within (same fit b _ _) b.riverStep, fun i => within (same fit b _ _) (b.arcStep i)⟩
  cases half
  · intro d fit
    exact ⟨fun b => (free fit).false (lift fit b)⟩
  · intro d fit b earlier
    exact free fit (lift fit b) earlier

section Grouped

variable {I V : Type*}

/-- Concatenate a row's restrictions to the ordered group labels. -/
def regroupIncidenceRows {c : ℕ} (group : V → Fin c) (paths : I → List V) (i : I) : List V :=
  (List.finRange c).flatMap (fun g => (paths i).filter (fun v => group v = g))

theorem mem_regroupIncidenceRows {c : ℕ} (group : V → Fin c) (paths : I → List V) (i : I) (v : V) :
    v ∈ regroupIncidenceRows group paths i ↔ v ∈ paths i := by
  simp only [regroupIncidenceRows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨fun ⟨_, on, _⟩ => on, fun on => ⟨group v, on, rfl⟩⟩

private theorem grouped_list_nodup {C : Type*} [DecidableEq C] (group : V → C)
    {groups : List C} (distinct : groups.Nodup) (row : List V) (simple : row.Nodup) :
    (groups.flatMap (fun g => row.filter (fun v => group v = g))).Nodup := by
  induction groups with
  | nil => simp
  | cons g tail ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons]
    apply List.Nodup.append (List.Nodup.filter _ simple) (ih tailDistinct)
    intro v inHead inTail
    obtain ⟨_, atHead⟩ := List.mem_filter.mp inHead
    obtain ⟨other, on, atOther⟩ := List.mem_flatMap.mp inTail
    have same := (of_decide_eq_true atHead).symm.trans (of_decide_eq_true (List.mem_filter.mp atOther).2)
    exact fresh (same ▸ on)

private theorem grouped_list_filter {C : Type*} [DecidableEq C] (group : V → C)
    {groups : List C} (distinct : groups.Nodup) (g : C) (on : g ∈ groups) (row : List V) :
    (groups.flatMap (fun a => row.filter (fun v => group v = a))).filter (fun v => group v = g) =
      row.filter (fun v => group v = g) := by
  induction groups with
  | nil => cases on
  | cons a tail ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.filter_append]
    by_cases equal : a = g
    · subst a
      have tailEmpty :
          (tail.flatMap (fun a => row.filter (fun v => group v = a))).filter (fun v => group v = g) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x found inG
        obtain ⟨q, qt, qx⟩ := List.mem_flatMap.mp found
        have same := (of_decide_eq_true (List.mem_filter.mp qx).2).symm.trans (of_decide_eq_true inG)
        exact fresh (same ▸ qt)
      rw [tailEmpty, List.append_nil]
      apply List.filter_eq_self.mpr
      exact fun _ h => (List.mem_filter.mp h).2
    · have headEmpty : (row.filter (fun v => group v = a)).filter (fun v => group v = g) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x found inG
        exact equal ((of_decide_eq_true (List.mem_filter.mp found).2).symm.trans (of_decide_eq_true inG))
      rw [headEmpty, List.nil_append]
      exact ih tailDistinct ((List.mem_cons.mp on).resolve_left (Ne.symm equal))

theorem regroupIncidenceRows_perm [DecidableEq V] {c : ℕ} (group : V → Fin c) (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (i : I) :
    (regroupIncidenceRows group paths i).Perm (paths i) :=
  (List.perm_ext_iff_of_nodup (grouped_list_nodup group (List.nodup_finRange c) (paths i) (simple i))
    (simple i)).mpr (mem_regroupIncidenceRows group paths i)

theorem listBefore_of_regroupIncidenceRows_same_group [LinearOrder V] {c : ℕ}
    (group : V → Fin c) (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    {i : I} {x y : V} (same : group x = group y)
    (forward : Before (regroupIncidenceRows group paths) i x y) : Before paths i x y := by
  let p (v : V) : Bool := decide (group v = group x)
  let kept (j : I) := (regroupIncidenceRows group paths j).filter p
  have beforeCut : Before kept i x y :=
    (listBefore_sublist_iff ((regroupIncidenceRows_perm group paths simple i).nodup_iff.mpr (simple i))
      List.filter_sublist (List.mem_filter.mpr ⟨forward.1, by simp [p]⟩)
      (List.mem_filter.mpr ⟨forward.2.1, by simp [p, same]⟩)).mpr forward
  have equality (j : I) : kept j = (paths j).filter p :=
    grouped_list_filter group (List.nodup_finRange c) (group x) (List.mem_finRange _) (paths j)
  rw [funext equality] at beforeCut
  exact listBefore_of_sublist (simple i) List.filter_sublist beforeCut

/-- Grouping a row by these labels preserves the mass, incidences,
and the entire selected bridge exclusion. -/
theorem localOrderAdmissible_regroupIncidenceRows {c : ℕ} [LinearOrder I] [LinearOrder V]
    (group : V → Fin c) (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    {k : ℕ} {half : Bool} (clusters : IncidenceCycleGroups paths group k)
    (free : localOrderAdmissible half k paths) :
    localOrderAdmissible half k (regroupIncidenceRows group paths) :=
  localOrderAdmissible_of_incidence_cycle_group_reorder group (mem_regroupIncidenceRows group paths)
    (fun _ _ _ => listBefore_of_regroupIncidenceRows_same_group group paths simple) clusters free

end Grouped

section Canonical

open Finset

variable {I : Type*} {n : ℕ}

/-- Join two vertex labels if a short incidence cycle contains both. -/
noncomputable def incidenceCycleGroupArcs (paths : I → List (Fin n)) (k : ℕ) : Arcs (Fin n) := by
  classical
  exact univ.filter fun e =>
    ∃ (root : I ⊕ Fin n) (walk : (pathIncidenceGraph paths).Walk root root),
      walk.IsCycle ∧ walk.length ≤ 2*k ∧ Sum.inr e.1 ∈ walk.support ∧ Sum.inr e.2 ∈ walk.support

/-- Components of short incidence cycles give a canonical valid grouping. -/
theorem incidenceCycleGroups_componentLabel (paths : I → List (Fin n)) (k : ℕ) :
    IncidenceCycleGroups paths (componentLabel (incidenceCycleGroupArcs paths k)) k := by
  classical
  intro root walk cycle short x y onX onY
  let arcs := incidenceCycleGroupArcs paths k
  have forward : OnlineReachabilityPreservers.Edge arcs x y :=
    mem_filter.mpr ⟨mem_univ _, root, walk, cycle, short, onX, onY⟩
  have reverse : OnlineReachabilityPreservers.Edge arcs y x :=
    mem_filter.mpr ⟨mem_univ _, root, walk, cycle, short, onY, onX⟩
  exact componentLabel_eq.mpr ⟨Relation.ReflTransGen.single forward, Relation.ReflTransGen.single reverse⟩

/-- The canonical grouping makes the short-cycle components
consecutive on every row, preserving the selected bridge exclusion. -/
theorem localOrderAdmissible_regroup_short_incidence_cycles [LinearOrder I]
    (paths : I → List (Fin n)) (simple : ∀ i, (paths i).Nodup) {half : Bool} {k : ℕ}
    (free : localOrderAdmissible half k paths) :
    let grouped := regroupIncidenceRows (componentLabel (incidenceCycleGroupArcs paths k)) paths
    (∀ i, (grouped i).Perm (paths i)) ∧ localOrderAdmissible half k grouped :=
  ⟨regroupIncidenceRows_perm _ paths simple,
    localOrderAdmissible_regroupIncidenceRows _ paths simple
      (incidenceCycleGroups_componentLabel paths k) free⟩

end Canonical

end OnlineReachabilityPreservers
