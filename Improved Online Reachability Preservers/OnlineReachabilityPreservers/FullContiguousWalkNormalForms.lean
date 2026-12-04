import OnlineReachabilityPreservers.FullContiguousSplitWalks
import OnlineReachabilityPreservers.RainbowListSearch

/-! Classify the shortest competing walks with unique intersections
at the boundary of full cutoffs six and seven. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] {paths : I → List V} {omitted : I} {s t : V} {l : ℕ}

/-- Distinct rows intersect at most once. In a shortest competing walk
any repeated parent has at least two intervening comparisons. -/
theorem shortest_otherRowWalk_repeat_gap
    (w : OtherRowWalk paths omitted s t l)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → l ≤ q)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {a b : ℕ} (ab : a < b) (bound : b < l) (same : w.row a = w.row b) :
    a+3 ≤ b := by
  obtain ⟨vertices, descending⟩ := shortest_otherRowWalk w (fun other => short other)
  have notNext (i : ℕ) (room : i+1 < l) : w.row i ≠ w.row (i+1) := by
    intro equal
    have one := (w.step i (by omega)).2
    rw [equal] at one
    have two := (w.step (i+1) room).2
    have back := descending i (i+1) (by omega) room equal
    exact (lt_irrefl _ : ¬ ((paths (w.row (i+1))).idxOf (w.vertex i)) < _)
      (one.2.2.trans (two.2.2.trans back.2.2))
  by_contra! tooClose
  have twoApart : b = a+2 := by
    by_contra! nonadjacent
    have next : b = a+1 := by omega
    exact notNext a (by omega) (next ▸ same)
  have first := (w.step a (by omega)).2
  have mid := (w.step (a+1) (by omega)).2
  have last := (w.step b bound).2
  rw [← same, twoApart] at last
  have repeatedVertex := unique (notNext a (by omega)) first.2.1 mid.1 last.1 mid.2.1
  exact vertices (a+1) (a+2) (by omega) (by omega) repeatedVertex

/-- A repeated parent in a shortest competing walk needs at least
two comparisons outside the interval spanned by the two selected
appearances. Zero violates unique intersections. One forms a full bridge of size three. -/
theorem shortest_otherRowWalk_repeat_extensions
    (w : OtherRowWalk paths omitted s t l)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → l ≤ q)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {k : ℕ} (free : BridgeFree (Before paths) k) (three : 3 ≤ k)
    (forward : Before paths omitted s t) {a b : ℕ}
    (ab : a < b) (bound : b < l) (same : w.row a = w.row b) :
    2 ≤ a + (l-(b+1)) := by
  obtain ⟨_, descending⟩ := shortest_otherRowWalk w (fun other => short other)
  have back := descending a b ab bound same
  have first := w.step a (by omega)
  have last := w.step b bound
  by_contra! insufficient
  by_cases noPrefix : a = 0
  · by_cases noSuffix : b+1 = l
    · have fromStart : s ∈ paths (w.row b) := by
        have atStart := first.2.1
        rwa [same, noPrefix, w.first] at atStart
      have atEnd : t ∈ paths (w.row b) := by
        have finish := last.2.2.1
        rwa [noSuffix, w.last] at finish
      exact listBefore_ne forward (unique last.1 fromStart forward.1 atEnd forward.2.1)
    · have index : b+2 = l := by omega
      obtain ⟨suffixAway, suffix⟩ := w.step (b+1) (by omega)
      have suffixSeparate : w.row b ≠ w.row (b+1) := by
        intro same
        have gap := shortest_otherRowWalk_repeat_gap w (fun other => short other) (@unique)
          (show b < b+1 by omega) (show b+1 < l by omega) same
        omega
      rw [index, w.last] at suffix
      rw [noPrefix, w.first] at back
      exact (free three).false (threeListBridge last.1 suffixSeparate.symm suffixAway back forward suffix)
  · have onePrefix : a = 1 := by omega
    have index : b+1 = l := by omega
    obtain ⟨prefixAway, prefixStep⟩ := w.step 0 (by omega)
    have prefixSeparate : w.row 0 ≠ w.row a := by
      intro same
      have gap := shortest_otherRowWalk_repeat_gap w (fun other => short other) (@unique)
        (show 0 < a by omega) (show a < l by omega) same
      omega
    rw [w.first, Nat.zero_add, ← onePrefix] at prefixStep
    rw [index, w.last, ← same] at back
    exact (free three).false (threeListBridge first.1.symm prefixAway prefixSeparate forward back prefixStep)

/-- Every repeated-row configuration in a shortest competing walk
through cutoff seven has six arcs, with exactly two intervening arcs
and exactly two extensions. -/
theorem shortest_otherRowWalk_repeat_shape_seven
    (w : OtherRowWalk paths omitted s t l)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → l ≤ q)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (forward : Before paths omitted s t)
    (shortWalk : l+1 ≤ 7) {a b : ℕ}
    (ab : a < b) (bound : b < l) (same : w.row a = w.row b) :
    l = 6 ∧ b = a+3 ∧ a ≤ 2 := by
  have gap := shortest_otherRowWalk_repeat_gap w (fun other => short other) (@unique) ab bound same
  have extensions := shortest_otherRowWalk_repeat_extensions w (fun other => short other)
    (@unique) free (by decide) forward ab bound same
  omega

/-- Any shortest bounded walk competing with a comparison of a
full-free family repeats a row. Otherwise its vertices and rows
already form a bridge in the original family. -/
theorem shortest_otherRowWalk_exists_repeat
    (w : OtherRowWalk paths omitted s t l)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → l ≤ q)
    {k : ℕ} (free : BridgeFree (Before paths) k) (forward : Before paths omitted s t)
    (small : l+1 ≤ k) : ∃ a b, a < b ∧ b < l ∧ w.row a = w.row b := by
  by_contra! noRepeat
  cases l with
  | zero => exact listBefore_ne forward (w.first.symm.trans w.last)
  | succ d =>
    have shape := (shortest_otherRowWalk w (fun other => short other)).1
    let bridge : Bridge (Before paths) d := {
      vertex := fun a => w.vertex a.val
      arc := fun a => w.row a.val
      river := omitted
      distinctVertices := by
        intro i j eq
        by_contra distinct
        rcases lt_or_gt_of_ne distinct with ij | ji
        · exact shape i.val j.val ij (by omega) eq
        · exact shape j.val i.val ji (by omega) eq.symm
      distinctArcs := by
        intro i j eq
        by_contra distinct
        rcases lt_or_gt_of_ne distinct with ij | ji
        · exact noRepeat i.val j.val ij j.isLt eq
        · exact noRepeat j.val i.val ji i.isLt eq.symm
      river_ne_arc := fun a => (w.step a.val a.isLt).1.symm
      riverStep := by simpa only [Fin.val_zero, Fin.val_last, w.first, w.last] using forward
      arcStep := fun a => (w.step a.val a.isLt).2
    }
    exact (free (show d+2 ≤ k by omega)).false bridge

/-- In the unique-intersection case the bounded test is automatic
at all cutoffs through six. The relevant shortest walk would need
at least six steps. -/
theorem noShortOtherRowWalk_of_fullFree_unique_le_six
    (paths : I → List V)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {k : ℕ} (free : BridgeFree (Before paths) k) (six : k ≤ 6) :
    NoShortOtherRowWalk paths k := by
  classical
  intro i x y l small compare
  refine ⟨fun w => ?_⟩
  have existsWalk : ∃ l, Nonempty (OtherRowWalk paths i x y l) := ⟨l, ⟨w⟩⟩
  obtain ⟨shortest⟩ := Nat.find_spec existsWalk
  have short {q} (other : OtherRowWalk paths i x y q) : Nat.find existsWalk ≤ q :=
    Nat.find_min' existsWalk ⟨other⟩
  have bound := short w
  obtain ⟨a, b, order, inside, same⟩ :=
    shortest_otherRowWalk_exists_repeat shortest (fun other => short other) free compare (by omega)
  have gap := shortest_otherRowWalk_repeat_gap shortest (fun other => short other)
    (@unique) order inside same
  have extensions := shortest_otherRowWalk_repeat_extensions shortest (fun other => short other)
    (@unique) free (by omega) compare order inside same
  omega

/-- With unique intersections, full cutoff seven only needs a test for
six-step competing walks with a repeated row three positions apart.
The first appearance is at position zero, one, or two. -/
theorem noShortOtherRowWalk_seven_iff_no_six_step_repeat
    (paths : I → List V)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) :
    NoShortOtherRowWalk paths 7 ↔
      ∀ ⦃i x y⦄, Before paths i x y → ∀ w : OtherRowWalk paths i x y 6,
        ∀ a ≤ 2, w.row a ≠ w.row (a+3) := by
  classical
  constructor
  · intro noWalk i x y forward w
    exact (noWalk (l := 6) (by decide) forward).false w |>.elim
  · intro excludes i x y l small compare
    refine ⟨fun w => ?_⟩
    have existsWalk : ∃ l, Nonempty (OtherRowWalk paths i x y l) := ⟨l, ⟨w⟩⟩
    obtain ⟨candidate⟩ := Nat.find_spec existsWalk
    have short {q} (other : OtherRowWalk paths i x y q) : Nat.find existsWalk ≤ q :=
      Nat.find_min' existsWalk ⟨other⟩
    have bound := short w
    have bestSmall : Nat.find existsWalk+1 ≤ 7 := by omega
    obtain ⟨a, b, order, inside, same⟩ :=
      shortest_otherRowWalk_exists_repeat candidate (fun other => short other) free compare bestSmall
    obtain ⟨length, position, first⟩ := shortest_otherRowWalk_repeat_shape_seven candidate
      (fun other => short other) (@unique) free compare bestSmall order inside same
    have actual (length : ℕ) (c : OtherRowWalk paths i x y length)
        (six : length = 6) (same : c.row a = c.row (a+3)) : False := by
      subst length
      exact excludes compare c a first same
    exact actual _ candidate length (by rwa [← position])

/-- A shortest six-step competing walk cannot have repetitions on
neighboring first positions. Such rows would intersect at both
junctions of the relevant arcs. -/
theorem shortest_otherRowWalk_no_neighboring_repeats
    (w : OtherRowWalk paths omitted s t 6)
    (short : ∀ {q}, OtherRowWalk paths omitted s t q → 6 ≤ q)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {a : ℕ} (room : a+4 < 6) (same₁ : w.row a = w.row (a+3))
    (same₂ : w.row (a+1) = w.row (a+4)) : False := by
  have distinct : w.row a ≠ w.row (a+1) := by
    intro equal
    have gap := shortest_otherRowWalk_repeat_gap w (fun other => short other) (@unique)
      (show a < a+1 by omega) (show a+1 < 6 by omega) equal
    omega
  have mainEarly := (w.step a (by omega)).2.2.1
  have nextEarly := (w.step (a+1) (by omega)).2.1
  have mainLate := (w.step (a+3) (by omega)).2.2.1
  have nextLate := (w.step (a+4) room).2.1
  rw [← same₁] at mainLate
  rw [← same₂] at nextLate
  have equal := unique distinct mainEarly nextEarly mainLate nextLate
  exact (shortest_otherRowWalk w (fun other => short other)).1 (a+1) (a+4) (by omega) (by omega) equal

namespace SourceAudit

/-- This full-free family has a cutoff-seven competing walk that revisits
two different rows, with two intervening steps between each pair of uses. -/
def twoRepeatWalkRows : Fin 5 → List (Fin 7) :=
  ![[3,4,0,1],[5,6,2,3],[1,2],[4,5],[0,6]]

local instance (i : Fin 5) (x y : Fin 7) : Decidable (Before twoRepeatWalkRows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem twoRepeatWalk_search :
    ∀ (fuel i : Fin 5) (x y : Fin 7), Before twoRepeatWalkRows i x y →
      rainbowSearch twoRepeatWalkRows fuel.val ((List.finRange 5).filter fun j => decide (j ≠ i)) x y = false := by
  decide +kernel

theorem twoRepeatWalk_fullFree (k : ℕ) : BridgeFree (Before twoRepeatWalkRows) k :=
  fun d _ => isEmpty_bridge_of_rainbowSearch twoRepeatWalkRows twoRepeatWalk_search d

local instance (i : Fin 5) (x : Fin 7) : Decidable (x ∈ twoRepeatWalkRows i) :=
  decidable_of_iff ((twoRepeatWalkRows i).contains x = true) List.contains_iff_mem

set_option maxHeartbeats 3000000 in
theorem twoRepeatWalk_unique :
    ∀ (i j : Fin 5) (x y : Fin 7), i ≠ j →
      x ∈ twoRepeatWalkRows i → x ∈ twoRepeatWalkRows j →
      y ∈ twoRepeatWalkRows i → y ∈ twoRepeatWalkRows j → x = y := by
  decide +kernel

theorem twoRepeatWalk_bad_seven : ¬ NoShortOtherRowWalk twoRepeatWalkRows 7 := by
  intro safe
  let rows : Fin 6 → Fin 5 := ![0,2,1,0,3,1]
  have walk : OtherRowWalk twoRepeatWalkRows 4 0 6 6 := by
    refine ⟨fun i => ⟨i % 7, Nat.mod_lt _ (by decide)⟩, fun i => rows ⟨i % 6, Nat.mod_lt _ (by decide)⟩,
      by decide, by decide, ?_⟩
    intro q bound
    interval_cases q <;> decide
  exact (safe (i := 4) (x := 0) (y := 6) (l := 6) (by decide) (by decide)).false walk

theorem twoRepeatWalk_good_six : NoShortOtherRowWalk twoRepeatWalkRows 6 :=
  noShortOtherRowWalk_of_fullFree_unique_le_six twoRepeatWalkRows
    (fun {i j x y} ne xi xj yi yj => twoRepeatWalk_unique i j x y ne xi xj yi yj) (twoRepeatWalk_fullFree 6) le_rfl

/-- Applying the common length width two to those rows actually
creates a full bridge of size seven. -/
theorem twoRepeatWalk_width_two_creates_full_seven :
    Nonempty (Bridge (Before (splitListPaths twoRepeatWalkRows 2)) 5) := by
  let J := ListBlockIndex twoRepeatWalkRows 2
  let river : J := ⟨4, ⟨0, by decide⟩⟩
  let arc : Fin 6 → J :=
    ![⟨0, ⟨1, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩,
      ⟨0, ⟨0, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩]
  refine ⟨⟨id, arc, river, Function.injective_id, ?_, ?_, ?_, ?_⟩⟩
  · intro a b eq
    fin_cases a <;> fin_cases b <;> first | rfl | exact ((by decide : arc _ ≠ arc _) eq).elim
  · intro i same
    have projected := congrArg (fun j : J => j.fst) same
    fin_cases i <;> revert projected <;> decide
  · unfold BeforeIn
    decide
  · intro i
    fin_cases i <;> unfold BeforeIn <;> decide

end SourceAudit

end OnlineReachabilityPreservers
