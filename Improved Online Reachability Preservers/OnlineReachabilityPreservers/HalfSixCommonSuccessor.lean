import OnlineReachabilityPreservers.HalfSixRepairOutputAverage
import OnlineReachabilityPreservers.HalfLatestRowComparisons

/-! Ordered predecessor regions for half-bridge-free path systems. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Prod.Lex
local notation "Before" => SourceAudit.BeforeIn

section Comparison

variable {I V : Type*} [LinearOrder I] [DecidableEq V]

/-- Comparisons between two vertices with a common successor agree with
lexicographic order by their respective arrival at that successor. -/
theorem listBefore_common_successor_order {paths : I → List V}
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (free : HalfBridgeFree (Before paths) 3) {a b r : I} {u v w : V}
    (uw : Before paths a u w) (vw : Before paths b v w) (uv : Before paths r u v) :
    toLex (a, (paths a).idxOf u) < toLex (b, (paths b).idxOf v) := by
  classical
  apply Prod.Lex.toLex_lt_toLex.mpr
  by_cases same : a = b
  · subst b
    have eq : r = a := by
      by_contra diff
      exact listBefore_ne uv (unique diff uv.1 uw.1 uv.2.1 vw.1)
    subst r
    exact Or.inr ⟨rfl, uv.2.2⟩
  · have ra : r ≠ a := by
      intro eq
      subst r
      exact listBefore_ne vw (unique same uv.2.1 vw.1 uw.2.1 vw.2.1)
    have rb : r ≠ b := by
      intro eq
      subst r
      exact listBefore_ne uw (unique same uw.1 uv.1 uw.2.1 vw.2.1)
    have earlier : ¬ b < a := fun tooEarly =>
      free (by decide) (threeListBridge rb ra.symm same uv vw uw) tooEarly
    exact Or.inl (lt_of_le_of_ne (le_of_not_gt earlier) same)

end Comparison

/-- Assign a candidate successor to each label and keep one successor class
in each row. A retained label must have a strict comparison to its successor. -/
noncomputable def successorClassRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n) : Fin p → List (Fin n) := by
  classical
  exact fun i => (paths i).filter fun x =>
    decide (sinkOf x = rowSink i ∧ ∃ j, Before paths j x (sinkOf x))

private theorem successorClassRows_sublist {n p : ℕ} (paths : Fin p → List (Fin n))
    (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n) (i : Fin p) :
    (successorClassRows paths sinkOf rowSink i).Sublist (paths i) := List.filter_sublist

private theorem mem_successorClassRows {n p : ℕ} {paths : Fin p → List (Fin n)}
    {sinkOf : Fin n → Fin n} {rowSink : Fin p → Fin n} {i : Fin p} {x : Fin n}
    (on : x ∈ successorClassRows paths sinkOf rowSink i) :
    sinkOf x = rowSink i ∧ ∃ j, Before paths j x (sinkOf x) := by
  classical
  simpa [successorClassRows] using (List.mem_filter.mp on).2

/-- One successor class per row admits a common rank that increases along
every retained comparison. Comparisons cannot cross successor classes. -/
theorem successorClassRows_exists_increasing_rank {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (free : HalfBridgeFree (Before paths) 3) (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n) :
    ∃ rank : Fin n → ℕ ×ₗ ℕ, ∀ {i x y}, Before (successorClassRows paths sinkOf rowSink) i x y →
      rank x < rank y := by
  classical
  let rank (x : Fin n) : ℕ ×ₗ ℕ :=
    if step : ∃ j, Before paths j x (sinkOf x) then
      toLex ((Classical.choose step).val, (paths (Classical.choose step)).idxOf x)
    else toLex (p, 0)
  refine ⟨rank, ?_⟩
  intro i x y step
  obtain ⟨xClass, xSuccessor⟩ := mem_successorClassRows step.1
  obtain ⟨yClass, ySuccessor⟩ := mem_successorClassRows step.2.1
  have shared : sinkOf x = sinkOf y := xClass.trans yClass.symm
  have xBefore := Classical.choose_spec xSuccessor
  have yBefore : Before paths (Classical.choose ySuccessor) y (sinkOf x) :=
    shared.symm ▸ Classical.choose_spec ySuccessor
  have original := listBefore_of_sublist (simple i) (successorClassRows_sublist paths sinkOf rowSink i) step
  have ordered := listBefore_common_successor_order (fun diff => unique diff) free xBefore yBefore original
  simp only [rank, dite_eq_left xSuccessor, dite_eq_left ySuccessor]
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases Prod.Lex.toLex_lt_toLex.mp ordered with smaller | ⟨same, position⟩
  · exact Or.inl smaller
  · exact Or.inr ⟨congrArg Fin.val same, position⟩

/-- The common rank forbids a directed comparison triangle. -/
theorem successorClassRows_no_directed_triangle {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (free : HalfBridgeFree (Before paths) 3) (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n) :
    IsEmpty (DirectedRowTriangle (successorClassRows paths sinkOf rowSink)) := by
  obtain ⟨rank, increases⟩ := successorClassRows_exists_increasing_rank paths simple
    (fun diff => unique diff) free sinkOf rowSink
  exact ⟨fun cycle => (increases (cycle.step 0)).not_gt
    ((increases (cycle.step 1)).trans (increases (cycle.step 2)))⟩

/-- If one successor class per row carries an `r`th of the original mass
after opposite-intersection pruning, it admits half-six output-average cleaning. -/
theorem regularization_list_output_average_half_six_of_successor_classes {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n)
    (massFloor : (∑ i, (paths i).length) ≤ r *
      (∑ i, (successorClassRows (removeOppositeIntersections paths) sinkOf rowSink i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let kept := successorClassRows pruned sinkOf rowSink
  have toPruned (i) : (pruned i).Sublist (paths i) := removeOppositeIntersections_sublist paths i
  have toKept (i) : (kept i).Sublist (pruned i) := successorClassRows_sublist pruned sinkOf rowSink i
  have sub (i) : (kept i).Sublist (paths i) := (toKept i).trans (toPruned i)
  have prunedSimple i : (pruned i).Nodup := (toPruned i).nodup (simple i)
  have prunedFree : HalfBridgeFree (Before pruned) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple toPruned free
  have unique {a b x y} (distinct : a ≠ b) (xa : x ∈ pruned a) (xb : x ∈ pruned b)
      (ya : y ∈ pruned a) (yb : y ∈ pruned b) : x = y :=
    removeOppositeIntersections_unique simple free (by decide) distinct xa xb ya yb
  have safe : HalfSixIntervalTrianglesSafe kept := by
    have prunedFree3 : HalfBridgeFree (Before pruned) 3 := by
      intro d size
      exact prunedFree (size.trans (by decide))
    have isEmpty := successorClassRows_no_directed_triangle pruned prunedSimple
      (fun diff => unique diff) prunedFree3 sinkOf rowSink
    have disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept :=
      fun _ tri => (isEmpty.false tri).elim
    exact disjoint.arrivalTrianglesSafe.intervalTrianglesSafe
  apply regularization_list_output_average_half_six_of_triangle_interval_repair
    paths kept simple free sub _ safe hn hp dense long massFloor
  intro a b x y diff xa xb ya yb
  exact unique diff ((toKept a).subset xa) ((toKept b).subset xb)
    ((toKept a).subset ya) ((toKept b).subset yb)

/-- Restrict every row to strict predecessors of the same label. -/
noncomputable def commonSuccessorRows {n p : ℕ} (paths : Fin p → List (Fin n)) (sink : Fin n) :
    Fin p → List (Fin n) :=
  successorClassRows paths (fun _ => sink) (fun _ => sink)

private theorem commonSuccessorRows_sublist {n p : ℕ} (paths : Fin p → List (Fin n))
    (sink : Fin n) (i : Fin p) : (commonSuccessorRows paths sink i).Sublist (paths i) :=
  successorClassRows_sublist paths (fun _ => sink) (fun _ => sink) i

/-- If the predecessors of one label in the opposite-pruned system carry
an `r`th of the original mass, they admit half-six output-average cleaning. -/
theorem regularization_list_output_average_half_six_of_common_successor {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (sink : Fin n)
    (massFloor : (∑ i, (paths i).length) ≤ r *
      (∑ i, (commonSuccessorRows (removeOppositeIntersections paths) sink i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_successor_classes paths simple free hn hp dense long
    (fun _ => sink) (fun _ => sink) massFloor

/-- Labels reachable by one strict row comparison from a fixed label. -/
noncomputable def strictSuccessorLabels {n p : ℕ} (paths : Fin p → List (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => ∃ j, Before paths j u w

/-- Every strict comparison has one tail, and half-two exclusion makes
comparisons from different rows distinct. -/
theorem sum_strictSuccessorLabels_card {n p k : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k) (two : 2 ≤ k) :
    (∑ u, (strictSuccessorLabels paths u).card) = ∑ i, (paths i).length.choose 2 := by
  classical
  let pairs := familyDirectedComparisons paths
  have fiber (u : Fin n) :
      pairs.filter (fun pair => pair.1 = u) =
        (strictSuccessorLabels paths u).map
          (⟨fun w => (u, w), fun _ _ equal => congrArg Prod.snd equal⟩ : Fin n ↪ Fin n × Fin n) := by
    ext pair
    rcases pair with ⟨v, w⟩
    simp only [pairs, mem_filter, mem_familyDirectedComparisons, mem_map, strictSuccessorLabels,
      mem_univ, true_and]
    constructor
    · rintro ⟨step, rfl⟩
      exact ⟨w, step, rfl⟩
    · rintro ⟨z, step, equal⟩
      change (u, z) = (v, w) at equal
      cases equal
      exact ⟨step, rfl⟩
  calc
    _ = ∑ u : Fin n, (pairs.filter fun pair => pair.1 = u).card := by
      simp only [fiber, card_map]
    _ = pairs.card := by
      simpa only [sum_const_nat, mul_one, mem_univ, filter_true] using
        (sum_fiberwise_eq_sum_filter pairs univ Prod.fst (fun _ => (1 : ℕ)))
    _ = _ := familyDirectedComparisons_card simple free two

/-- The sum of predecessor-region masses is exactly the comparison
outdegree sum weighted by original incidence multiplicity. -/
theorem sum_commonSuccessorRows_mass {n p : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    (∑ w, ∑ i, (commonSuccessorRows paths w i).length) =
    ∑ u, (occurrences (fun i => (paths i).toFinset) u).card * (strictSuccessorLabels paths u).card := by
  classical
  let cells := pieceIncidences paths univ
  let hasStep (u w : Fin n) := ∃ j, Before paths j u w
  have filt w : pieceIncidences (commonSuccessorRows paths w) univ = cells.filter (fun e => hasStep e.2 w) := by
    ext e
    simp [mem_pieceIncidences, commonSuccessorRows, successorClassRows, cells, hasStep]
  have splitAt (u : Fin n) : (cells.filter fun v => v.2 = u) =
      ((occurrences (fun i => (paths i).toFinset) u).map
        (⟨fun i => (i, u), fun _ _ same => congrArg Prod.fst same⟩ : Fin p ↪ Fin p × Fin n)) := by
    ext v
    rcases v with ⟨i, j⟩
    simp only [cells, mem_filter, mem_pieceIncidences, mem_univ, true_and, mem_map, mem_occurrences, List.mem_toFinset]
    constructor
    · rintro ⟨on, eq⟩
      subst j
      exact ⟨i, on, rfl⟩
    · rintro ⟨h, on, same⟩
      change (h, u) = (i, j) at same
      cases same
      exact ⟨on, rfl⟩
  calc
    _ = ∑ w : Fin n, ∑ e ∈ cells, if hasStep e.2 w then 1 else 0 := by
      apply sum_congr rfl
      intro w _
      rw [← pieceIncidences_card (fun i => (commonSuccessorRows_sublist paths w i).nodup (simple i)) univ,
        filt, card_filter]
    _ = ∑ e ∈ cells, ∑ w : Fin n, if hasStep e.2 w then 1 else 0 := sum_comm
    _ = ∑ e ∈ cells, (strictSuccessorLabels paths e.2).card := by
      apply sum_congr rfl
      intro e _
      simp only [strictSuccessorLabels, card_filter, hasStep]
    _ = ∑ u : Fin n, ∑ e ∈ cells.filter (fun e => e.2 = u), (strictSuccessorLabels paths e.2).card := by
      rw [sum_fiberwise_eq_sum_filter cells univ Prod.snd]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro u _
      have const : (∑ e ∈ cells.filter (fun e => e.2 = u), (strictSuccessorLabels paths e.2).card) =
          (cells.filter (fun e => e.2 = u)).card * (strictSuccessorLabels paths u).card :=
        sum_const_nat fun e on => congrArg (fun v => (strictSuccessorLabels paths v).card) (mem_filter.mp on).2
      rw [const, splitAt, card_map]

/-- A weighted forward-comparison bound guarantees a large common-successor
region and hence an indexed output-average half-six cleaner. -/
theorem regularization_list_output_average_half_six_of_weighted_successors {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (weighted : let pruned := removeOppositeIntersections paths
      (∑ i, (paths i).length) * n ≤
        r * ∑ u, (occurrences (fun i => (pruned i).toFinset) u).card * (strictSuccessorLabels pruned u).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  classical
  let pruned := removeOppositeIntersections paths
  let M := ∑ i, (paths i).length
  let mass := fun w => ∑ i, (commonSuccessorRows pruned w i).length
  have prunedSimple (i) : (pruned i).Nodup := (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have total : M * n ≤ ∑ w : Fin n, r * mass w := by
    rw [← mul_sum]
    exact weighted.trans_eq (congrArg (r * ·) (sum_commonSuccessorRows_mass pruned prunedSimple).symm)
  obtain ⟨w, large⟩ : ∃ w : Fin n, M ≤ r * mass w := by
    by_contra! small
    have nonempty : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using hn)
    have upper : (∑ w : Fin n, r * mass w) < ∑ _w : Fin n, M :=
      sum_lt_sum_of_nonempty nonempty (fun w _ => small w)
    exact (not_lt_of_ge total) (by simpa [Nat.mul_comm] using upper)
  exact regularization_list_output_average_half_six_of_common_successor paths simple free hn hp dense long w large

/-- A dense comparison relation with a degree floor on nonterminal labels
gives enough weighted successors for indexed half-six cleaning. -/
theorem regularization_list_output_average_half_six_of_successor_density {n p A B : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (degreeFloor : let pruned := removeOppositeIntersections paths
      ∀ u, 0 < (strictSuccessorLabels pruned u).card →
        (∑ i, (paths i).length) ≤ A * n * (occurrences (fun i => (pruned i).toFinset) u).card)
    (comparisonDensity : let pruned := removeOppositeIntersections paths
      n * n ≤ B * ∑ u, (strictSuccessorLabels pruned u).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * (A * B)) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let M := ∑ i, (paths i).length
  let degree (u : Fin n) := (occurrences (fun i => (pruned i).toFinset) u).card
  let successors (u : Fin n) := (strictSuccessorLabels pruned u).card
  let W := ∑ u, degree u * successors u
  have sumFloor : M * (∑ u, successors u) ≤ (A * n) * W := by
    unfold W
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro u _
    rw [← mul_assoc]
    by_cases active : 0 < successors u
    · exact Nat.mul_le_mul_right _ (degreeFloor u active)
    · simp [show successors u = 0 by omega]
  have large : (M * n) * n ≤ ((A * B) * W) * n := by
    calc
      (M * n) * n = M * (n * n) := mul_assoc _ _ _
      _ ≤ M * (B * ∑ u, successors u) := Nat.mul_le_mul_left _ comparisonDensity
      _ = B * (M * ∑ u, successors u) := by ring
      _ ≤ B * ((A * n) * W) := Nat.mul_le_mul_left _ sumFloor
      _ = ((A * B) * W) * n := by ring
  exact regularization_list_output_average_half_six_of_weighted_successors paths simple free hn hp dense long
    (Nat.le_of_mul_le_mul_right large hn)

/-- A successor-class repair gives distinct nonempty witnesses when the input
paths are distinct and nonempty. -/
theorem regularization_literal_output_average_half_six_of_successor_classes {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n)
    (massFloor : (∑ i, (paths i).length) ≤ r *
      (∑ i, (successorClassRows (removeOppositeIntersections paths) sinkOf rowSink i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, valid, allowed, retain, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * r) paths distinct nonempty simple free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_successor_classes
        paths simple free hn hp dense long sinkOf rowSink massFloor)
  rw [show 18 * (392 * r) = 7056 * r by ring] at retain
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, valid i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
