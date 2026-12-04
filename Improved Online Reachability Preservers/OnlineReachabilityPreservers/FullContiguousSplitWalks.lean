import OnlineReachabilityPreservers.FullRowRankSplitting

/-! Full bridges created by consecutive splitting are exactly detected
by bounded competing comparison walks in the original rows. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- A comparison walk of specified length with one row omitted. -/
structure OtherRowWalk {I V : Type*} [DecidableEq V] (paths : I → List V)
    (omitted : I) (s t : V) (length : ℕ) where
  vertex : ℕ → V
  row : ℕ → I
  first : vertex 0 = s
  last : vertex length = t
  step : ∀ q < length, row q ≠ omitted ∧ Before paths (row q) (vertex q) (vertex (q+1))

variable {I V : Type*} [DecidableEq V] {paths : I → List V} {omitted : I} {s t : V}

theorem exists_otherRowWalk (walk : Relation.ReflTransGen (OtherRowStep paths omitted) s t) :
    ∃ length, Nonempty (OtherRowWalk paths omitted s t length) := by
  classical
  induction walk with
  | refl => exact ⟨0, ⟨⟨fun _ => s, fun _ => omitted, rfl, rfl, by omega⟩⟩⟩
  | @tail mid dest _ edge IH =>
    obtain ⟨length, ⟨old⟩⟩ := IH
    obtain ⟨j, outside, step⟩ := edge
    let vertex q := if q = length+1 then dest else old.vertex q
    let row q := if q = length then j else old.row q
    refine ⟨length+1, ⟨⟨vertex, row, ?_, ?_, ?_⟩⟩⟩
    · simpa [vertex] using old.first
    · simp [vertex]
    · intro q inside
      by_cases last : q = length
      · subst q
        simpa [row, vertex, old.last] using And.intro outside step
      · have earlier : q < length := by omega
        have next : q+1 ≠ length+1 := by omega
        have beforeEnd : q ≠ length+1 := by omega
        simpa [row, vertex, last, next, beforeEnd] using old.step q earlier

theorem OtherRowWalk.toReflTransGen {l : ℕ} (walk : OtherRowWalk paths omitted s t l) :
    Relation.ReflTransGen (OtherRowStep paths omitted) s t := by
  have prefixWalk (q : ℕ) (bound : q ≤ l) :
      Relation.ReflTransGen (OtherRowStep paths omitted) s (walk.vertex q) := by
    induction q with
    | zero => rw [walk.first]
    | succ q previous =>
      obtain ⟨outside, comparison⟩ := walk.step q (by omega)
      exact (previous (by omega)).tail ⟨_, outside, comparison⟩
  exact walk.last ▸ prefixWalk l le_rfl

private def OtherRowWalk.skipRepeat {l a b : ℕ} (walk : OtherRowWalk paths omitted s t l)
    (order : a < b) (finish : b ≤ l) (same : walk.vertex a = walk.vertex b) :
    OtherRowWalk paths omitted s t (l-(b-a)) := by
  let shift q := if q < a then q else q+(b-a)
  have onLeft {q} (before : q < a) : shift q = q := ite_eq_left before
  have onRight {q} (after : a ≤ q) : shift q = q+(b-a) := ite_eq_right (Nat.not_lt.mpr after)
  have atCut : walk.vertex (shift a) = walk.vertex a := by
    have atB : shift a = b := by rw [onRight le_rfl]; omega
    rw [atB, same]
  refine ⟨walk.vertex ∘ shift, walk.row ∘ shift, ?_, ?_, ?_⟩
  · change walk.vertex (shift 0) = _
    rcases a with _ | a
    · exact atCut.trans walk.first
    · rw [onLeft (Nat.zero_lt_succ a), walk.first]
  · have room : a ≤ l-(b-a) := by omega
    have endIndex : shift (l-(b-a)) = l := by rw [onRight room]; omega
    exact (congrArg walk.vertex endIndex).trans walk.last
  · intro q inside
    change walk.row (shift q) ≠ omitted ∧
      Before paths (walk.row (shift q)) (walk.vertex (shift q)) (walk.vertex (shift (q+1)))
    by_cases before : q < a
    · rw [onLeft before]
      by_cases after : q+1 < a
      · rw [onLeft after]
        exact walk.step q (by omega)
      · have atBoundary : q+1 = a := by omega
        rw [atBoundary, atCut, ← atBoundary]
        exact walk.step q (by omega)
    · rw [onRight (by omega), onRight (by omega)]
      simpa only [Nat.add_right_comm q 1 (b-a)] using walk.step (q+(b-a)) (by omega)

private def OtherRowWalk.shortcut {l a b : ℕ} (walk : OtherRowWalk paths omitted s t l)
    (order : a < b) (finish : b < l)
    (direct : Before paths (walk.row b) (walk.vertex a) (walk.vertex (b+1))) :
    OtherRowWalk paths omitted s t (l-(b-a)) := by
  let position q := if q ≤ a then q else q+(b-a)
  let source q := if q < a then q else q+(b-a)
  have beforePosition {q} (before : q ≤ a) : position q = q := ite_eq_left before
  have afterPosition {q} (after : a < q) : position q = q+(b-a) := ite_eq_right (Nat.not_le.mpr after)
  have beforeSource {q} (before : q < a) : source q = q := ite_eq_left before
  have afterSource {q} (after : a ≤ q) : source q = q+(b-a) := ite_eq_right (Nat.not_lt.mpr after)
  refine ⟨walk.vertex ∘ position, walk.row ∘ source, ?_, ?_, ?_⟩
  · exact (congrArg walk.vertex (beforePosition (Nat.zero_le a))).trans walk.first
  · have room : a < l-(b-a) := by omega
    have endIndex : position (l-(b-a)) = l := by rw [afterPosition room]; omega
    exact (congrArg walk.vertex endIndex).trans walk.last
  · intro q inside
    change walk.row (source q) ≠ omitted ∧
      Before paths (walk.row (source q)) (walk.vertex (position q)) (walk.vertex (position (q+1)))
    rcases lt_trichotomy q a with before | same | after
    · rw [beforeSource before, beforePosition (by omega), beforePosition (by omega)]
      exact walk.step q (by omega)
    · subst q
      have crossing : source a = b := by rw [afterSource le_rfl]; omega
      have next : position (a+1) = b+1 := by rw [afterPosition (by omega)]; omega
      rw [crossing, beforePosition le_rfl, next]
      exact ⟨(walk.step b finish).1, direct⟩
    · rw [afterSource (by omega), afterPosition after, afterPosition (by omega)]
      simpa only [Nat.add_right_comm q 1 (b-a)] using walk.step (q+(b-a)) (by omega)

/-- The earliest and later uses of the same source row in a shortest
walk run through strictly descending, separated intervals of that row. -/
theorem shortest_otherRowWalk {l : ℕ} (w : OtherRowWalk paths omitted s t l)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → l ≤ q) :
    (∀ a b, a < b → b ≤ l → w.vertex a ≠ w.vertex b) ∧
    ∀ a b, a < b → b < l → w.row a = w.row b →
      Before paths (w.row b) (w.vertex (b+1)) (w.vertex a) := by
  have vertices (a b) (order : a < b) (inside : b ≤ l) : w.vertex a ≠ w.vertex b := by
    intro equal
    have contra := short (w.skipRepeat order inside equal)
    omega
  refine ⟨vertices, ?_⟩
  intro a b order inside same
  have first := (w.step a (by omega)).2.1
  have last := (w.step b inside).2.2.1
  rw [same] at first
  rcases listBefore_total first last (vertices a (b+1) (by omega) (by omega)) with shortcut | reverse
  · have contra := short (w.shortcut order inside shortcut)
    omega
  · exact reverse

/-- The consecutive sublist on an inclusive interval of source ranks. -/
def listIndexInterval (row : List V) (lo hi : ℕ) : List V :=
  row.filter fun v => decide (lo ≤ row.idxOf v ∧ row.idxOf v ≤ hi)

theorem mem_listIndexInterval {row : List V} {lo hi : ℕ} {v : V} :
    v ∈ listIndexInterval row lo hi ↔ v ∈ row ∧ lo ≤ row.idxOf v ∧ row.idxOf v ≤ hi := by
  simp [listIndexInterval]

/-- Distinct intervals at one source row share no incidences. Empty
pieces and unused source incidences are allowed. -/
def DisjointContiguousPieces {J : Type*} (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  (∀ j, ∃ lo hi, pieces j = listIndexInterval (paths (parent j)) lo hi) ∧
  ∀ ⦃a b x⦄, a ≠ b → parent a = parent b → x ∈ pieces a → x ∈ pieces b → False

theorem DisjointContiguousPieces.project {J : Type*} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    {i x y} (cmp : Before pieces i x y) : Before paths (parent i) x y := by
  obtain ⟨lo, hi, eq⟩ := contiguous.1 i
  exact listBefore_of_sublist (paths := fun j => paths (parent j)) (simple (parent i))
    (eq.symm ▸ List.filter_sublist) cmp

/-- A new bridge among disjoint consecutive pieces supplies a forward
walk omitting its river's parent. At full arc count the entire bridge
chain already avoids that parent. -/
theorem Bridge.exists_short_otherRowWalk_and_parent_exclusion {J : Type*} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    {d : ℕ} (bridge : Bridge (Before pieces) d) :
    ∃ x y q, q ≤ d+1 ∧ Before paths (parent bridge.river) x y ∧
      Nonempty (OtherRowWalk paths (parent bridge.river) x y q) ∧
      (q = d+1 → ∀ a, parent (bridge.arc a) ≠ parent bridge.river) := by
  classical
  let own := parent bridge.river
  let rank := (paths own).idxOf
  let v (i : ℕ) := bridge.vertex ⟨min i (d+1), by omega⟩
  have vAt (i : Fin (d+2)) : v i.val = bridge.vertex i := by
    have bound : i.val ≤ d+1 := by omega
    simp [v, Nat.min_eq_left bound, Fin.eta]
  have first : v 0 = bridge.vertex 0 := vAt 0
  have last : v (d+1) = bridge.vertex (Fin.last (d+1)) := vAt (Fin.last (d+1))
  have riverComparison := contiguous.project simple bridge.riverStep
  let high (j : ℕ) := j ≤ d+1 ∧ v j ∈ paths own ∧ rank (v 0) < rank (v j)
  have existsHigh : ∃ j, high j := ⟨d+1, le_rfl, by simpa only [last] using riverComparison.2.1,
    by simpa only [rank, own, first, last] using riverComparison.2.2⟩
  let hi := Nat.find existsHigh
  have hiProperties : high hi := Nat.find_spec existsHigh
  have hiPos : 0 < hi := by
    by_contra! zero
    have eq : hi = 0 := by omega
    exact (lt_irrefl _ : ¬ rank (v 0) < rank (v 0)) (eq ▸ hiProperties).2.2
  let lo := Nat.findGreatest (fun j => v j ∈ paths own) (hi-1)
  have loHi : lo < hi := by
    have bound : lo ≤ hi-1 := Nat.findGreatest_le _
    omega
  have loOn : v lo ∈ paths own := Nat.findGreatest_spec (P := fun j => v j ∈ paths own) (Nat.zero_le (hi-1)) (by
    simpa only [first] using riverComparison.1)
  have lowRank : rank (v lo) ≤ rank (v 0) := by
    by_contra! upward
    exact loHi.not_ge (Nat.find_min' existsHigh ⟨loHi.le.trans hiProperties.1, loOn, upward⟩)
  have gap (j : ℕ) (above : lo < j) (below : j < hi) : v j ∉ paths own := by
    intro on
    exact above.not_ge (Nat.le_findGreatest (P := fun j => v j ∈ paths own) (by omega) on)
  let vertex q := v (lo+q)
  let row q := parent (bridge.arc ⟨min (lo+q) d, by omega⟩)
  let extracted : OtherRowWalk paths own (v lo) (v hi) (hi-lo) := by
    refine ⟨vertex, row, ?_, ?_, ?_⟩
    · simp [vertex]
    · simp [vertex, Nat.add_sub_of_le loHi.le]
    · intro q within
      have pos : lo+q < hi := by omega
      have qBound : lo+q ≤ d := by have bound := hiProperties.1; omega
      let a : Fin (d+1) := ⟨lo+q, by omega⟩
      have rowEq : row q = parent (bridge.arc a) := by simp [row, a, Nat.min_eq_left qBound]
      have arcStart : vertex q = bridge.vertex a.castSucc := vAt a.castSucc
      have arcEnd : vertex (q+1) = bridge.vertex a.succ := by
        simpa only [vertex, a, Fin.val_succ, ← Nat.add_assoc] using vAt a.succ
      have arcStep : Before pieces (bridge.arc a) (vertex q) (vertex (q+1)) := by
        rw [arcStart, arcEnd]
        exact bridge.arcStep a
      rw [rowEq]
      refine ⟨?_, contiguous.project simple arcStep⟩
      intro same
      change parent (bridge.arc a) = own at same
      have sourceOn : vertex q ∈ paths own := by
        rw [← same]
        exact (contiguous.project simple arcStep).1
      have targetOn : vertex (q+1) ∈ paths own := by
        rw [← same]
        exact (contiguous.project simple arcStep).2.1
      have atLo : lo+q = lo := by
        by_contra! unequal
        exact gap (lo+q) (by omega) pos sourceOn
      have atHi : lo+(q+1) = hi := by
        by_contra! unequal
        exact gap (lo+(q+1)) (by omega) (by omega) targetOn
      obtain ⟨low, high, eq⟩ := contiguous.1 (bridge.arc a)
      have arcX := arcStep.1
      have arcY := arcStep.2.1
      rw [eq] at arcX arcY
      have pairStart := (mem_listIndexInterval.mp arcX).2.1
      have pairEnd := (mem_listIndexInterval.mp arcY).2.2
      have startInside : v 0 ∈ pieces (bridge.arc a) := by
        rw [eq]
        apply mem_listIndexInterval.mpr
        refine ⟨?_, ?_, ?_⟩
        · rw [same, first]
          exact riverComparison.1
        · dsimp only [vertex] at pairStart
          rw [same, atLo] at pairStart
          rw [same]
          exact pairStart.trans lowRank
        · dsimp only [vertex] at pairEnd
          rw [same, atHi] at pairEnd
          rw [same]
          exact hiProperties.2.2.le.trans pairEnd
      exact contiguous.2 (bridge.river_ne_arc a) same.symm (first.symm ▸ bridge.riverStep.1) startInside

  have lengthBound : hi-lo ≤ d+1 := by have upper := hiProperties.1; omega
  refine ⟨v lo, v hi, hi-lo, lengthBound,
    ⟨loOn, hiProperties.2.1, lowRank.trans_lt hiProperties.2.2⟩, ⟨extracted⟩, ?_⟩
  intro whole a
  have atStart : lo = 0 := by have endBound := hiProperties.1; omega
  have onWalk : a.val < hi-lo := by rw [whole]; exact a.isLt
  have correctRow : extracted.row a.val = parent (bridge.arc a) := by
    change row a.val = parent (bridge.arc a)
    have bound : a.val ≤ d := by omega
    simp [row, atStart, Nat.min_eq_left bound, Fin.eta]
  rw [← correctRow]
  exact (extracted.step a.val onWalk).1

/-- A bridge among disjoint consecutive pieces gives a forward walk
omitting its river's parent, of length at most the bridge arc count. -/
theorem Bridge.exists_short_otherRowWalk {J : Type*} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    {d : ℕ} (bridge : Bridge (Before pieces) d) :
    ∃ x y q, q ≤ d+1 ∧ Before paths (parent bridge.river) x y ∧
      Nonempty (OtherRowWalk paths (parent bridge.river) x y q) := by
  obtain ⟨x, y, l, bound, comparison, walk, _⟩ :=
    bridge.exists_short_otherRowWalk_and_parent_exclusion contiguous simple
  exact ⟨x, y, l, bound, comparison, walk⟩

/-- A competing walk of length l can be made into a bridge with at
most l arcs using disjoint consecutive pieces. -/
theorem exists_bridge_in_contiguous_pieces_of_otherRowWalk
    (simple : ∀ i, (paths i).Nodup) (forward : Before paths omitted s t)
    {l : ℕ} (walk : OtherRowWalk paths omitted s t l) :
    ∃ (J : Type) (pieces : J → List V) (parent : J → I) (d : ℕ),
      DisjointContiguousPieces paths pieces parent ∧ d+1 ≤ l ∧
      Nonempty (Bridge (Before pieces) d) := by
  classical
  have existsWalk : ∃ q, Nonempty (OtherRowWalk paths omitted s t q) := ⟨l, ⟨walk⟩⟩
  obtain ⟨foundWalk⟩ := Nat.find_spec existsWalk
  have lengthPos : 0 < Nat.find existsWalk := by
    by_contra! nonpos
    have eq : Nat.find existsWalk = 0 := by omega
    rw [eq] at foundWalk
    exact listBefore_ne forward (foundWalk.first.symm.trans foundWalk.last)
  obtain ⟨d, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero lengthPos.ne'
  let minWalk : OtherRowWalk paths omitted s t (d+1) := by
    change OtherRowWalk paths omitted s t d.succ
    rwa [← lengthEq]
  have short {q} (other : OtherRowWalk paths omitted s t q) : d+1 ≤ q := by
    change d.succ ≤ q
    rw [← lengthEq]
    exact Nat.find_min' existsWalk ⟨other⟩
  have shortBound := short walk
  obtain ⟨distinct, intervals⟩ := shortest_otherRowWalk minWalk (fun other => short other)
  let J := Option (Fin (d+1))
  let parent : J → I
    | none => omitted
    | some a => minWalk.row a.val
  let lower (a : Fin (d+1)) := (paths (parent (.some a))).idxOf (minWalk.vertex a.val)
  let upper (a : Fin (d+1)) := (paths (parent (.some a))).idxOf (minWalk.vertex (a.val+1))
  let pieces : J → List V
    | none => listIndexInterval (paths omitted) ((paths omitted).idxOf s) ((paths omitted).idxOf t)
    | some a => listIndexInterval (paths (parent (.some a))) (lower a) (upper a)
  have apart {a b : Fin (d+1)} (ordered : a < b) (same : parent (.some a) = parent (.some b))
      {x : V} (one : x ∈ pieces (.some a)) (two : x ∈ pieces (.some b)) : False := by
    have descending := intervals a.val b.val ordered b.isLt same
    have minA := (mem_listIndexInterval.mp one).2.1
    have maxB := (mem_listIndexInterval.mp two).2.2
    dsimp only [lower, upper] at minA maxB
    rw [same] at minA
    exact descending.2.2.not_ge (minA.trans maxB)
  have contiguous : DisjointContiguousPieces paths pieces parent := by
    constructor
    · rintro (_ | a)
      · exact ⟨_, _, rfl⟩
      · exact ⟨lower a, upper a, rfl⟩
    · rintro (_ | a) (_ | b) x ne same ax bx
      · exact ne rfl
      · exact (minWalk.step b.val b.isLt).1 same.symm
      · exact (minWalk.step a.val a.isLt).1 same
      · have distinctPieces : a ≠ b := fun h => ne (congrArg some h)
        rcases lt_or_gt_of_ne distinctPieces with ab | ba
        · exact apart ab same ax bx
        · exact apart ba same.symm bx ax
  have stepSurvives {i x y} (onX : x ∈ pieces i) (onY : y ∈ pieces i)
      (old : Before paths (parent i) x y) : Before pieces i x y := by
    rcases listBefore_total onX onY (listBefore_ne old) with direct | reverse
    · exact direct
    · exact (lt_asymm old.2.2 (contiguous.project simple reverse).2.2).elim
  have walkStep (a : Fin (d+1)) :
      Before pieces (some a) (minWalk.vertex a.val) (minWalk.vertex (a.val+1)) := by
    have old := (minWalk.step a.val a.isLt).2
    refine stepSurvives (mem_listIndexInterval.mpr ⟨old.1, le_rfl, old.2.2.le⟩)
      (mem_listIndexInterval.mpr ⟨old.2.1, old.2.2.le, le_rfl⟩) old
  have riverStep : Before pieces none s t :=
    stepSurvives (mem_listIndexInterval.mpr ⟨forward.1, le_rfl, forward.2.2.le⟩)
      (mem_listIndexInterval.mpr ⟨forward.2.1, forward.2.2.le, le_rfl⟩) forward
  refine ⟨J, pieces, parent, d, contiguous, shortBound, ⟨?_⟩⟩
  refine ⟨fun a => minWalk.vertex a.val, some, none, ?_, Option.some_injective _, by simp, ?_,
    walkStep⟩
  · intro a b eq
    by_contra different
    rcases lt_or_gt_of_ne different with ab | ba
    · exact distinct a.val b.val ab (by omega) eq
    · exact distinct b.val a.val ba (by omega) eq.symm
  · simpa only [Fin.val_zero, Fin.val_last, minWalk.first, minWalk.last] using riverStep

/-- A cutoff-k comparison has no walk with at most k−1 steps on
the other rows. The walk may use another row several times. -/
def NoShortOtherRowWalk (paths : I → List V) (k : ℕ) : Prop :=
  ∀ ⦃i x y l⦄, l+1 ≤ k → Before paths i x y → IsEmpty (OtherRowWalk paths i x y l)

/-- The unbounded version of the walk criterion is exactly the
row-specific rank condition. -/
theorem hasRowRanks_iff_noShortOtherRowWalk_all (paths : I → List V) :
    HasRowRanks paths ↔ ∀ k, NoShortOtherRowWalk paths k := by
  rw [hasRowRanks_iff_no_forward_other_row_walk]
  constructor
  · intro noWalk k i x y l small forward
    exact ⟨fun walk => noWalk forward walk.toReflTransGen⟩
  · intro noWalk i x y forward reachable
    obtain ⟨l, ⟨walk⟩⟩ := exists_otherRowWalk reachable
    exact (noWalk (l+1) le_rfl forward).false walk

/-- Precisely the ordered path systems with no bounded competing
walk retain full exclusion through the cutoff under all disjoint
consecutive pieces, allowing omitted incidences. -/
theorem all_contiguous_pieces_fullFree_iff_no_short_otherRowWalk
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (k : ℕ) :
    (∀ (J : Type) (pieces : J → List V) (parent : J → I),
      DisjointContiguousPieces paths pieces parent → BridgeFree (Before pieces) k) ↔
    NoShortOtherRowWalk paths k := by
  constructor
  · intro safe i x y l limit forward
    refine ⟨fun walk => ?_⟩
    obtain ⟨J, pieces, parent, d, contiguous, shorter, ⟨bridge⟩⟩ :=
      exists_bridge_in_contiguous_pieces_of_otherRowWalk simple forward walk
    exact (safe J pieces parent contiguous (show d+2 ≤ k by omega)).false bridge
  · intro noWalk J pieces parent contiguous d limit
    refine ⟨fun bridge => ?_⟩
    obtain ⟨x, y, l, bound, forward, ⟨walk⟩⟩ := bridge.exists_short_otherRowWalk contiguous simple
    exact (noWalk (show l+1 ≤ k by omega) forward).false walk

/-- Keeping all source incidences has the same criterion. A partial
interval split can be completed by adding its omitted vertices as
singleton pieces, leaving any bridge already present in place. -/
theorem all_covering_contiguous_pieces_fullFree_iff_no_short_otherRowWalk
    {I V : Type} [DecidableEq V] (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (k : ℕ) :
    (∀ (J : Type) (pieces : J → List V) (parent : J → I),
      DisjointContiguousPieces paths pieces parent →
      (∀ i x, x ∈ paths i → ∃ j, parent j = i ∧ x ∈ pieces j) →
      BridgeFree (Before pieces) k) ↔ NoShortOtherRowWalk paths k := by
  classical
  constructor
  · intro safe
    apply (all_contiguous_pieces_fullFree_iff_no_short_otherRowWalk paths simple k).mp
    intro J pieces parent contiguous d cutoff
    let Missing := {p : I × V // p.2 ∈ paths p.1 ∧ ∀ j, parent j = p.1 → p.2 ∉ pieces j}
    let enlargedParent : J ⊕ Missing → I := Sum.elim parent (fun p => p.val.1)
    let enlarged : J ⊕ Missing → List V := Sum.elim pieces (fun p => [p.val.2])
    have isInterval (p : Missing) :
        [p.val.2] = listIndexInterval (paths p.val.1) ((paths p.val.1).idxOf p.val.2)
          ((paths p.val.1).idxOf p.val.2) := by
      symm
      let row := paths p.val.1
      have nodup : (listIndexInterval row (row.idxOf p.val.2) (row.idxOf p.val.2)).Nodup :=
        List.filter_sublist.nodup (simple _)
      have on : p.val.2 ∈ listIndexInterval row (row.idxOf p.val.2) (row.idxOf p.val.2) :=
        mem_listIndexInterval.mpr ⟨p.property.1, le_rfl, le_rfl⟩
      generalize value : listIndexInterval row (row.idxOf p.val.2) (row.idxOf p.val.2) = interval at nodup on ⊢
      cases interval with
      | nil => simp at on
      | cons y rest =>
        have atY : y = p.val.2 := by
          obtain ⟨_, lo, hi⟩ := mem_listIndexInterval.mp (value.symm ▸ List.mem_cons_self)
          exact ((List.idxOf_inj p.property.1).mp (Nat.le_antisymm lo hi)).symm
        subst y
        have empty : rest = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x onRest
          obtain ⟨_, lo, hi⟩ := mem_listIndexInterval.mp (value.symm ▸ List.mem_cons_of_mem _ onRest)
          have atX := (List.idxOf_inj p.property.1).mp (Nat.le_antisymm lo hi)
          exact (List.nodup_cons.mp nodup).1 (atX ▸ onRest)
        rw [empty]
    have contiguousEnlarged : DisjointContiguousPieces paths enlarged enlargedParent := by
      constructor
      · rintro (j | p)
        · exact contiguous.1 j
        · exact ⟨_, _, isInterval p⟩
      · rintro (a | a) (b | b) x ne same ax bx
        · exact contiguous.2 (fun eq => ne (congrArg Sum.inl eq)) same ax bx
        · have eq : x = b.val.2 := List.mem_singleton.mp bx
          exact b.property.2 a same (eq ▸ ax)
        · have eq : x = a.val.2 := List.mem_singleton.mp ax
          exact a.property.2 b same.symm (eq ▸ bx)
        · have eq : a = b := Subtype.ext (Prod.ext same
            ((List.mem_singleton.mp ax).symm.trans (List.mem_singleton.mp bx)))
          exact ne (congrArg Sum.inr eq)
    have cover i x (on : x ∈ paths i) : ∃ j, enlargedParent j = i ∧ x ∈ enlarged j := by
      by_cases present : ∃ j, parent j = i ∧ x ∈ pieces j
      · obtain ⟨j, eq, on⟩ := present
        exact ⟨.inl j, eq, on⟩
      · have miss : ∀ j, parent j = i → x ∉ pieces j := fun j eq on => present ⟨j, eq, on⟩
        exact ⟨.inr ⟨(i, x), on, miss⟩, rfl, List.mem_singleton_self x⟩
    exact ⟨fun bridge => (safe _ _ _ contiguousEnlarged cover cutoff).false
      (bridge.mapPaths Sum.inl Sum.inl_injective (fun _ _ _ step => step))⟩
  · intro noWalk J pieces parent contiguous _
    exact (all_contiguous_pieces_fullFree_iff_no_short_otherRowWalk paths simple k).mpr
      noWalk J pieces parent contiguous

section WidthSplits

variable {W : Type} [LinearOrder W] {J : Type} [LinearOrder J] [Fintype J]

omit [LinearOrder J] [Fintype J] in
/-- The ordinary width rule is a disjoint interval split, including
the zero-width convention that keeps a row together. -/
theorem splitListPaths_disjointContiguousPieces (paths : J → List W) (width : ℕ) :
    DisjointContiguousPieces paths (splitListPaths paths width) (·.fst) := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases zero : width = 0
    · subst width
      have blockZero : i.snd.val = 0 := by
        have bound := i.snd.isLt
        change i.snd.val < blockCount (paths i.fst).toFinset 0 at bound
        simpa [blockCount] using bound
      refine ⟨0, (paths i.fst).length, ?_⟩
      change localPathBlock _ _ _ = listIndexInterval _ _ _
      unfold localPathBlock listIndexInterval
      apply List.filter_congr
      intro v on
      simp [blockZero, (List.idxOf_lt_length_of_mem on).le]
    · refine ⟨i.snd.val*width, i.snd.val*width+width-1, ?_⟩
      change localPathBlock _ _ _ = listIndexInterval _ _ _
      unfold localPathBlock listIndexInterval
      apply List.filter_congr
      intro v _
      simp only [Nat.div_eq_iff (Nat.pos_of_ne_zero zero)]
  · intro a b x distinct same one two
    exact splitListPaths_disjoint distinct same one two

theorem NoShortOtherRowWalk.splitListVertices {paths : J → List W} {k : ℕ}
    (free : NoShortOtherRowWalk paths k) (simple : ∀ i, (paths i).Nodup) (width : ℕ) :
    NoShortOtherRowWalk (splitListVertices paths width) k := by
  intro i x y l small compare
  refine ⟨fun walk => ?_⟩
  apply (free small (splitListVertices_step (simple i) compare)).false
  refine ⟨fun q => (walk.vertex q).fst, walk.row, ?_, ?_, ?_⟩
  · rw [walk.first]
  · rw [walk.last]
  · intro q inside
    obtain ⟨distinct, step⟩ := walk.step q inside
    exact ⟨distinct, splitListVertices_step (simple _) step⟩

/-- A bounded walk test on the original rows is enough to justify
both ordinary width splits through the prescribed full cutoff. -/
theorem listRegularizedPaths_fullFree_of_no_short_otherRowWalk
    (paths : J → List W) (simple : ∀ i, (paths i).Nodup) {k : ℕ}
    (free : NoShortOtherRowWalk paths k) (D L : ℕ) :
    BridgeFree (Before (listRegularizedPaths paths D L)) k := by
  let copied := splitListVertices paths D
  have copiedSimple (i) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  exact (all_contiguous_pieces_fullFree_iff_no_short_otherRowWalk copied copiedSimple k).mpr
    (free.splitListVertices simple D) _ _ _ (splitListPaths_disjointContiguousPieces copied L)

end WidthSplits

end OnlineReachabilityPreservers
