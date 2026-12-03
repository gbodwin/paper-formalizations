import OnlineReachabilityPreservers.ComponentSplitCleaning
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin
import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.LocalInducedPaths
import OnlineReachabilityPreservers.SteinerCutFlow

/-! Integral clipping with row and vertex caps chosen simultaneously. -/

namespace OnlineReachabilityPreservers

open Finset

section IncidenceFlow

variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]

private abbrev IncidenceNode (I V : Type*) := Option (Option (I ⊕ V))

private noncomputable local instance : LinearOrder (IncidenceNode I V) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

private abbrev source : IncidenceNode I V := none
private abbrev sink : IncidenceNode I V := some none
private abbrev rowNode (i : I) : IncidenceNode I V := some (some (.inl i))
private abbrev vertexNode (v : V) : IncidenceNode I V := some (some (.inr v))

private def incidenceCapacity (paths : I → List V) (L D : ℕ) : ArcFlow (IncidenceNode I V)
  | (none, some (some (.inl _))) => L
  | (some (some (.inl i)), some (some (.inr v))) => if v ∈ paths i then 1 else 0
  | (some (some (.inr _)), some none) => D
  | _ => 0

omit [Fintype I] [LinearOrder I] [Fintype V] in
private theorem incidenceCapacity_nonneg (paths : I → List V) (L D : ℕ)
    (e : IncidenceNode I V × IncidenceNode I V) : 0 ≤ incidenceCapacity paths L D e := by
  unfold incidenceCapacity
  split <;> positivity

private theorem cutArcFlow_sum_indicators {A : Type*} [LinearOrder A] [Fintype A]
    (f : ArcFlow A) (W : Finset A) :
    cutArcFlow f W = ∑ u, if u ∈ W then (∑ v, if v ∉ W then f (u,v) else 0) else 0 := by
  calc
    _ = ∑ u ∈ W, ∑ v, if v ∉ W then f (u,v) else 0 := by
      apply sum_congr rfl
      intro u _
      rw [← sum_filter]
      rw [show (univ.filter (fun v => v ∉ W)) = Wᶜ by ext v; simp]
    _ = _ := by
      have expand := sum_filter (s := (univ : Finset A)) (fun u => u ∈ W)
        (fun u => ∑ v, if v ∉ W then f (u,v) else 0)
      have keep : univ.filter (fun u => u ∈ W) = W := by ext u; simp
      rw [keep] at expand
      exact expand

private theorem incidenceCapacity_cut (paths : I → List V) (L D : ℕ)
    (W : Finset (IncidenceNode I V)) (start : source ∈ W) (finish : sink ∉ W) :
    let A : Finset V := univ.filter (fun v => vertexNode v ∉ W)
    let B : Finset I := univ.filter (fun i => rowNode i ∈ W)
    cutArcFlow (incidenceCapacity paths L D) W =
      (L * Bᶜ.card + D * Aᶜ.card + ∑ i ∈ B, ((paths i).toFinset ∩ A).card : ℕ) := by
  classical
  let A : Finset V := univ.filter (fun v => vertexNode v ∉ W)
  let B : Finset I := univ.filter (fun i => rowNode i ∈ W)
  have rowCharge :
      (∑ i : I, if rowNode i ∉ W then (L : ℤ) else 0) = (L * Bᶜ.card : ℕ) := by
    rw [← sum_filter]
    have support : univ.filter (fun i : I => rowNode i ∉ W) = Bᶜ := by ext i; simp [B]
    rw [support, sum_const, nsmul_eq_mul]
    push_cast
    ring
  have vertexCharge :
      (∑ v : V, if vertexNode v ∈ W then (D : ℤ) else 0) = (D * Aᶜ.card : ℕ) := by
    rw [← sum_filter]
    have support : univ.filter (fun v : V => vertexNode v ∈ W) = Aᶜ := by ext v; simp [A]
    rw [support, sum_const, nsmul_eq_mul]
    push_cast
    ring
  have rectangle (i : I) :
      (∑ v : V, if vertexNode v ∉ W then if v ∈ paths i then (1 : ℤ) else 0 else 0) =
        (((paths i).toFinset ∩ A).card : ℤ) := by
    calc
      _ = ∑ v : V, if v ∈ (paths i).toFinset ∩ A then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro v _
        simp only [mem_inter, List.mem_toFinset, A, mem_filter, mem_univ, true_and]
        by_cases hv : vertexNode v ∈ W <;> simp [hv]
      _ = _ := by
        rw [← sum_filter]
        rw [show (univ.filter (fun v => v ∈ (paths i).toFinset ∩ A)) =
          (paths i).toFinset ∩ A by ext v; simp]
        simp
  have rectangleSum :
      (∑ i : I, if rowNode i ∈ W then ∑ v : V,
        if vertexNode v ∉ W then if v ∈ paths i then (1 : ℤ) else 0 else 0 else 0) =
        ((∑ i ∈ B, ((paths i).toFinset ∩ A).card : ℕ) : ℤ) := by
    simp only [rectangle, Nat.cast_sum]
    rw [← sum_filter]
  have splitNodes (f : IncidenceNode I V → ℤ) :
      (∑ u, f u) = f source + (f sink + ((∑ i, f (rowNode i)) + ∑ v, f (vertexNode v))) := by
    simp only [Fintype.sum_option, Fintype.sum_sum_type, source, sink, rowNode, vertexNode]
  let cap := incidenceCapacity paths L D
  have toSource (u) : cap (u, source) = 0 := by
    rcases u with _ | (_ | (_ | _)) <;> rfl
  have fromSink (u) : cap (sink, u) = 0 := by
    rcases u with _ | (_ | (_ | _)) <;> rfl
  have sourceSink : cap (source, sink) = 0 := rfl
  have sourceRow (i) : cap (source, rowNode i) = L := rfl
  have sourceVertex (v) : cap (source, vertexNode v) = 0 := rfl
  have rowSink (i) : cap (rowNode i, sink) = 0 := rfl
  have rowRow (i j) : cap (rowNode i, rowNode j) = 0 := rfl
  have rowVertex (i v) : cap (rowNode i, vertexNode v) = if v ∈ paths i then 1 else 0 := rfl
  have vertexSink (v) : cap (vertexNode v, sink) = D := rfl
  have vertexRow (v i) : cap (vertexNode v, rowNode i) = 0 := rfl
  have vertexVertex (v w) : cap (vertexNode v, vertexNode w) = 0 := rfl
  change cutArcFlow cap W = _
  rw [cutArcFlow_sum_indicators]
  simp_rw [splitNodes]
  simp only [start, finish, ite_true, not_true_eq_false, not_false_eq_true,
    toSource, fromSink, sourceSink, sourceRow, sourceVertex, rowSink, rowRow, rowVertex,
    vertexSink, vertexRow, vertexVertex, sum_const_zero, add_zero, zero_add, ite_self]
  change (∑ i : I, if rowNode i ∉ W then ↑L else 0) +
    ((∑ i : I, if rowNode i ∈ W then
      (∑ v : V, if vertexNode v ∉ W then if v ∈ paths i then (1 : ℤ) else 0 else 0) else 0) +
    (∑ v : V, if vertexNode v ∈ W then ↑D else 0)) =
      (L * Bᶜ.card + D * Aᶜ.card + ∑ i ∈ B, ((paths i).toFinset ∩ A).card : ℕ)
  rw [rowCharge, vertexCharge, rectangleSum]
  push_cast
  ring

omit [LinearOrder I] in
private theorem subrows_of_incidenceFlow {paths : I → List V} {L D t : ℕ}
    {flow : ArcFlow (IncidenceNode I V)}
    (simple : ∀ i, (paths i).Nodup)
    (valid : ValidArcFlow (incidenceCapacity paths L D) source sink t flow) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ i, (kept i).length ≤ L) ∧
      (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ D) ∧
      (∑ i, (kept i).length) = t := by
  classical
  let kept (i : I) := (paths i).filter (fun v => decide (flow (rowNode i, vertexNode v) = 1))
  have sub (i : I) : (kept i).Sublist (paths i) := List.filter_sublist
  have supp (i : I) (v : V) :
      v ∈ kept i ↔ v ∈ paths i ∧ flow (rowNode i, vertexNode v) = 1 := by
    simp only [kept, List.mem_filter, decide_eq_true_eq]
  have reverseZero {u v : IncidenceNode I V}
      (z : incidenceCapacity paths L D (v,u) = 0) : 0 ≤ flow (u,v) := by
    have upper := valid.upper (v,u)
    rw [z] at upper
    rw [valid.skew u v]
    omega
  have absent {u v : IncidenceNode I V} (direct : incidenceCapacity paths L D (u,v) = 0)
      (reverse : incidenceCapacity paths L D (v,u) = 0) : flow (u,v) = 0 := by
    have upper := valid.upper (u,v)
    rw [direct] at upper
    exact le_antisymm upper (reverseZero reverse)
  have bit (i : I) (v : V) :
      flow (rowNode i, vertexNode v) = if v ∈ kept i then 1 else 0 := by
    have below := valid.upper (rowNode i, vertexNode v)
    have above := reverseZero (u := rowNode i) (v := vertexNode v) rfl
    change _ ≤ (if v ∈ paths i then 1 else 0) at below
    by_cases onPath : v ∈ paths i <;> by_cases unit : flow (rowNode i, vertexNode v) = 1 <;>
      simp only [supp, onPath, unit, true_and, false_and, ite_true, ite_false] at below ⊢ <;> omega
  have rowCount (i : I) : ((kept i).length : ℤ) = ∑ v, flow (rowNode i, vertexNode v) := by
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i))]
    simp only [bit]
    rw [← sum_filter]
    rw [show (univ.filter (fun v => v ∈ kept i)) = (kept i).toFinset by ext v; simp]
    simp
  have vertexCount (v : V) :
      ((occurrences (fun i => (kept i).toFinset) v).card : ℤ) =
        ∑ i, flow (rowNode i, vertexNode v) := by
    simp only [bit]
    rw [← sum_filter]
    simp [occurrences]
  have splitSum (u : IncidenceNode I V) : divergence flow u =
      flow (u, source) + (flow (u, sink) +
        ((∑ i, flow (u, rowNode i)) + ∑ v, flow (u, vertexNode v))) := by
    simp only [divergence, Fintype.sum_option, Fintype.sum_sum_type, source, sink, rowNode, vertexNode]
  have rowBalance (i : I) : (∑ v, flow (rowNode i, vertexNode v)) = flow (source, rowNode i) := by
    have balanced := valid.balance (rowNode i)
    have noSink : flow (rowNode i, sink) = 0 := absent rfl rfl
    have noRow (j : I) : flow (rowNode i, rowNode j) = 0 := absent rfl rfl
    have notSource : (rowNode i : IncidenceNode I V) ≠ source := by simp [rowNode, source]
    have notSink : (rowNode i : IncidenceNode I V) ≠ sink := by simp [rowNode, sink]
    rw [splitSum, ite_eq_right notSource, ite_eq_right notSink] at balanced
    simp only [noSink, noRow, sum_const_zero, zero_add, sub_self] at balanced
    rw [valid.skew (rowNode i) source] at balanced
    omega
  have vertexBalance (v : V) :
      (∑ i, flow (rowNode i, vertexNode v)) = flow (vertexNode v, sink) := by
    have balanced := valid.balance (vertexNode v)
    have noSource : flow (vertexNode v, source) = 0 := absent rfl rfl
    have noVertex (w : V) : flow (vertexNode v, vertexNode w) = 0 := absent rfl rfl
    have notSource : (vertexNode v : IncidenceNode I V) ≠ source := by simp [vertexNode, source]
    have notSink : (vertexNode v : IncidenceNode I V) ≠ sink := by simp [vertexNode, sink]
    have flip (i : I) : flow (vertexNode v, rowNode i) = -flow (rowNode i, vertexNode v) :=
      valid.skew _ _
    rw [splitSum, ite_eq_right notSource, ite_eq_right notSink] at balanced
    simp only [noSource, noVertex, flip, sum_const_zero, sum_neg_distrib, zero_add, add_zero,
      sub_self] at balanced
    omega
  have sourceBalance : (∑ i, flow (source, rowNode i)) = t := by
    have balanced := valid.balance (source : IncidenceNode I V)
    have noLoop : flow (source, source) = 0 := absent rfl rfl
    have noSink : flow (source, sink) = 0 := absent rfl rfl
    have noVertex (v : V) : flow (source, vertexNode v) = 0 := absent rfl rfl
    have apart : (source : IncidenceNode I V) ≠ sink := by simp [source, sink]
    rw [splitSum, ite_eq_left rfl, ite_eq_right apart] at balanced
    simpa only [noLoop, noSink, noVertex, sum_const_zero, add_zero, zero_add, sub_zero] using balanced
  refine ⟨kept, sub, ?_, ?_, ?_⟩
  · intro i
    have cap := valid.upper (source, rowNode i)
    change flow (source, rowNode i) ≤ (L : ℤ) at cap
    have bound := ((rowCount i).trans (rowBalance i)).le.trans cap
    exact_mod_cast bound
  · intro v
    have cap := valid.upper (vertexNode v, sink)
    change flow (vertexNode v, sink) ≤ (D : ℤ) at cap
    have bound := ((vertexCount v).trans (vertexBalance v)).le.trans cap
    exact_mod_cast bound
  · have h : (∑ i, ((kept i).length : ℤ)) = (t : ℤ) := by
      simpa only [rowCount, rowBalance] using sourceBalance
    exact_mod_cast h

/-- The capacitated incidence network selects sublists of exact mass
when every row and vertex subrectangle has the required cut capacity. -/
theorem exists_capped_subrows_of_incidence_cuts (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (L D t : ℕ) (cut : ∀ (A : Finset V) (B : Finset I),
      t ≤ L * Bᶜ.card + D * Aᶜ.card + ∑ i ∈ B, ((paths i).toFinset ∩ A).card) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ i, (kept i).length ≤ L) ∧
      (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ D) ∧
      (∑ i, (kept i).length) = t := by
  classical
  let cap := incidenceCapacity paths L D
  have nonnegative := incidenceCapacity_nonneg paths L D
  have all : findLowCapacityCut cap source sink t = none := by
    apply (findLowCapacityCut_eq_none nonnegative).mpr
    intro W start finish
    rw [incidenceCapacity_cut paths L D W start finish]
    exact_mod_cast cut _ _
  have flow := findLowCapacityCut_spec cap source sink t nonnegative
  rw [all] at flow
  exact subrows_of_incidenceFlow simple flow


private theorem capped_subrows_mass_le_incidence_cut {paths kept : I → List V}
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i))
    {L D : ℕ} (length : ∀ i, (kept i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ D)
    (A : Finset V) (B : Finset I) :
    (∑ i, (kept i).length) ≤ L * Bᶜ.card + D * Aᶜ.card +
      ∑ i ∈ B, ((paths i).toFinset ∩ A).card := by
  classical
  let marks (i : I) := (kept i).toFinset
  have split (i : I) : (kept i).length = (marks i ∩ A).card + (marks i ∩ Aᶜ).card := by
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i))]
    change (marks i).card = _
    rw [← card_union_of_disjoint (disjoint_left.mpr (fun v left right =>
      (mem_compl.mp (mem_inter.mp right).2) (mem_inter.mp left).2))]
    congr 1
    ext v
    simp only [mem_union, mem_inter, mem_compl]
    tauto
  have rows : (∑ i ∈ Bᶜ, (kept i).length) ≤ L * Bᶜ.card := by
    calc
      _ ≤ ∑ _ ∈ Bᶜ, L := sum_le_sum fun i _ => length i
      _ = _ := by simp [Nat.mul_comm]
  have onTarget :
      (∑ i ∈ B, (marks i ∩ A).card) ≤ ∑ i ∈ B, ((paths i).toFinset ∩ A).card := by
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro v on
    obtain ⟨here, allowed⟩ := mem_inter.mp on
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp here)), allowed⟩
  have otherVertices :
      (∑ i ∈ B, (marks i ∩ Aᶜ).card) ≤ D * Aᶜ.card := by
    calc
      _ ≤ ∑ i, (marks i ∩ Aᶜ).card := sum_le_sum_of_subset (subset_univ B)
      _ = ∑ v, (occurrences (fun i => marks i ∩ Aᶜ) v).card := (sum_occurrences _).symm
      _ = ∑ v ∈ Aᶜ, (occurrences marks v).card := by
        have filtered : univ.filter (fun v => v ∈ Aᶜ) = Aᶜ := by ext v; simp
        rw [show (∑ v ∈ Aᶜ, (occurrences marks v).card) =
          ∑ v, if v ∈ Aᶜ then (occurrences marks v).card else 0 by rw [← sum_filter, filtered]]
        apply sum_congr rfl
        intro v _
        by_cases member : v ∈ Aᶜ
        · rw [ite_eq_left member]
          congr 1
          ext i
          simp only [mem_occurrences, mem_inter, member, and_true]
        · rw [ite_eq_right member]
          apply card_eq_zero.mpr
          ext i
          simp only [mem_occurrences, mem_inter, member, and_false]
          simp
      _ ≤ ∑ _ ∈ Aᶜ, D := sum_le_sum fun v _ => degree v
      _ = _ := by simp [Nat.mul_comm]
  rw [← sum_add_sum_compl B (fun i => (kept i).length)]
  rw [show (∑ i ∈ B, (kept i).length) = ∑ i ∈ B, ((marks i ∩ A).card + (marks i ∩ Aᶜ).card)
    from sum_congr rfl (fun i _ => split i), sum_add_distrib]
  omega

/-- Minimum incidence cuts exactly characterize when simultaneous row and
vertex clipping can retain a specified number of incidences. -/
theorem exists_capped_subrows_iff_incidence_cuts (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (L D t : ℕ) :
    (∃ kept : I → List V, (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ i, (kept i).length ≤ L) ∧
      (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ D) ∧
      (∑ i, (kept i).length) = t) ↔
    ∀ (A : Finset V) (B : Finset I),
      t ≤ L * Bᶜ.card + D * Aᶜ.card + ∑ i ∈ B, ((paths i).toFinset ∩ A).card := by
  constructor
  · rintro ⟨kept, sub, length, degree, mass⟩ A B
    rw [← mass]
    exact capped_subrows_mass_le_incidence_cut simple sub length degree A B
  · exact exists_capped_subrows_of_incidence_cuts paths simple L D t

end IncidenceFlow


/-- The minimum incidence cut exceeds the peeling charge for the chosen
support, with widths and charges calculated at the original averages. -/
def frozenIncidenceCutMargin {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (n p M : ℕ) (rows : I → List V) : Prop :=
  ∀ (A : Finset V) (B : Finset I),
    ((M - 1) / (4 * n)) * Fintype.card V + ((M - 1) / (4 * p)) * Fintype.card I <
      (4 * M / p) * Bᶜ.card + (4 * M / n) * Aᶜ.card +
        ∑ i ∈ B, ((rows i).toFinset ∩ A).card

/-- The cut condition captures exactly the positive charge margin
obtainable by selecting sublists under the two original width bounds. -/
theorem frozenIncidenceCutMargin_iff_capped_subrows {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
    {n p M : ℕ} {rows : I → List V} (simple : ∀ i, (rows i).Nodup) :
    frozenIncidenceCutMargin n p M rows ↔
      ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
        (∀ i, (kept i).length ≤ 4 * M / p) ∧
        (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ 4 * M / n) ∧
        ((M - 1) / (4 * n)) * Fintype.card V + ((M - 1) / (4 * p)) * Fintype.card I <
          ∑ i, (kept i).length := by
  constructor
  · intro cut
    let charge := ((M - 1) / (4 * n)) * Fintype.card V + ((M - 1) / (4 * p)) * Fintype.card I
    obtain ⟨kept, sub, length, degree, mass⟩ := exists_capped_subrows_of_incidence_cuts rows simple
      (4 * M / p) (4 * M / n) (charge + 1) (fun A B => Nat.succ_le_of_lt (cut A B))
    exact ⟨kept, sub, length, degree, mass.symm ▸ Nat.lt_succ_self charge⟩
  · rintro ⟨kept, sub, length, degree, mass⟩ A B
    exact mass.trans_le (capped_subrows_mass_le_incidence_cut simple sub length degree A B)

/-- Choose the row and vertex support before optimizing the capped
sublists. A positive minimum-cut margin yields (M/8) at the original
averages, preserving either bridge cutoff. -/
theorem regularization_list_frozen_of_rectangle_incidence_cuts {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (vertices : Finset (Fin n)) (selected : Finset (Fin p))
    (cut : frozenIncidenceCutMargin n p (∑ i, (paths i).length)
      (restrictListPaths paths vertices selected)) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let rows := restrictListPaths paths vertices selected
  have rowsSimple (i : selected) : (rows i).Nodup := restrictListPath_nodup (simple i.val) vertices
  have rowsAllowed : localOrderAdmissible half k rows := by
    cases half
    · exact restrictListPaths_fullFree simple allowed vertices selected
    · exact restrictListPaths_halfFree simple allowed vertices selected
  obtain ⟨kept, sub, length, degree, mass⟩ :=
    (frozenIncidenceCutMargin_iff_capped_subrows rowsSimple).mp cut
  have keptSimple (i : selected) : (kept i).Nodup := (sub i).nodup (rowsSimple i)
  have lifts (i : selected) (x y : vertices) (step : SourceAudit.BeforeIn kept i x y) :
      SourceAudit.BeforeIn rows i x y :=
    listBefore_of_sublist (rowsSimple i) (sub i) step
  have keptAllowed : localOrderAdmissible half k kept := by
    cases half
    · intro j size
      exact ⟨fun b => (rowsAllowed size).false (b.mapPaths id Function.injective_id lifts)⟩
    · intro j size b earlier
      exact rowsAllowed size (b.mapPaths id Function.injective_id lifts) earlier
  have upper : (∑ i, (kept i).length) ≤ M := by
    calc
      _ ≤ ∑ i : selected, (paths i.val).length := by
        apply sum_le_sum
        intro i _
        refine (sub i).length_le.trans ?_
        change (restrictListPath (paths i.val) vertices).length ≤ _
        rw [restrictListPath_length (simple i.val), ← List.toFinset_card_of_nodup (simple i.val)]
        exact card_le_card inter_subset_left
      _ = ∑ i ∈ selected, (paths i).length := selected.sum_coe_sort (fun i => (paths i).length)
      _ ≤ M := sum_le_sum_of_subset (subset_univ _)
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle kept keptSimple keptAllowed
    hn hp dense long length degree upper (univ : Finset vertices) (univ : Finset selected) ?_ ?_ ?_
  · simpa using card_le_univ vertices
  · simpa using card_le_univ selected
  · simp only [card_univ, inter_univ]
    refine mass.trans_le (sum_le_sum fun i _ => ?_)
    exact (List.toFinset_card_of_nodup (keptSimple i)).ge

/-- The same capacity certificate gives a literal distinct nonempty
witness when the original family has that interpretation. -/
theorem regularization_list_frozen_distinct_of_rectangle_incidence_cuts
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (vertices : Finset (Fin n)) (selected : Finset (Fin p))
    (cut : frozenIncidenceCutMargin n p (∑ i, (paths i).length)
      (restrictListPaths paths vertices selected)) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed two hn hp dense (by decide)
    (fun long => regularization_list_frozen_of_rectangle_incidence_cuts paths
      (fun i => (valid i).2) allowed hn hp dense long vertices selected cut)


/-- Failure of the global cut condition leaves a low-cost rectangle.
In the dense regime the labels omitted from that rectangle have small
combined proportions, with a quantitative tradeoff against residual mass. -/
theorem exists_small_incidence_cut_of_not_frozen_margin {n p : ℕ}
    (paths : Fin p → List (Fin n)) (hn : 0 < n) (hp : 0 < p)
    (dense : 8 * n ≤ ∑ i, (paths i).length) (long : 8 * p ≤ ∑ i, (paths i).length)
    (noMargin : ¬ frozenIncidenceCutMargin n p (∑ i, (paths i).length) paths) :
    let M := ∑ i, (paths i).length
    ∃ (A : Finset (Fin n)) (B : Finset (Fin p)),
      31 * M * (n * Bᶜ.card + p * Aᶜ.card) +
          8 * n * p * (∑ i ∈ B, ((paths i).toFinset ∩ A).card) ≤
        4 * n * p * (M - 1) := by
  classical
  let M := ∑ i, (paths i).length
  unfold frozenIncidenceCutMargin at noMargin
  push Not at noMargin
  obtain ⟨A, B, small⟩ := noMargin
  simp only [Fintype.card_fin] at small
  let raw := ∑ i ∈ B, ((paths i).toFinset ∩ A).card
  let cost := (4 * M / p) * Bᶜ.card + (4 * M / n) * Aᶜ.card + raw
  have charge (q : ℕ) : 4 * (((M - 1) / (4 * q)) * q) ≤ M - 1 := by
    calc
      _ = ((M - 1) / (4 * q)) * (4 * q) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have costSmall : 2 * cost ≤ M - 1 := by
    change cost ≤ ((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * p at small
    have a := charge n
    have b := charge p
    omega
  have scaledWidth (q : ℕ) (qPos : 0 < q) (qSmall : 8 * q ≤ M) :
      31 * M ≤ 8 * q * (4 * M / q) := by
    have pieces := Nat.mod_add_div (4 * M) q
    have rem := Nat.mod_lt (4 * M) qPos
    rw [Nat.mul_assoc]
    omega
  have rows := Nat.mul_le_mul_right (n * Bᶜ.card) (scaledWidth p hp long)
  have labels := Nat.mul_le_mul_right (p * Aᶜ.card) (scaledWidth n hn dense)
  refine ⟨A, B, ?_⟩
  change 31 * M * (n * Bᶜ.card + p * Aᶜ.card) + 8 * n * p * raw ≤ 4 * n * p * (M - 1)
  calc
    _ = 31 * M * (n * Bᶜ.card) + 31 * M * (p * Aᶜ.card) + 8 * n * p * raw := by ring
    _ ≤ 8 * p * (4 * M / p) * (n * Bᶜ.card) +
        8 * n * (4 * M / n) * (p * Aᶜ.card) + 8 * n * p * raw :=
      Nat.add_le_add_right (Nat.add_le_add rows labels) _
    _ = (4 * n * p) * (2 * cost) := by dsimp [cost]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ costSmall

end OnlineReachabilityPreservers
