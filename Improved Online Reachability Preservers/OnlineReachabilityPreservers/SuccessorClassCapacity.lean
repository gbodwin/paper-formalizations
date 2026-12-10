import OnlineReachabilityPreservers.HalfSixCommonSuccessor
import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! Bounds on successor-class repairs in full-three-free input. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- In a full-three-free family with unique row intersections, retained
nonterminal incidences on rows containing their successor number at most
one per label. The remaining incidences number at most one per row. This
allows retaining the successor itself. -/
theorem successor_class_repair_mass_le_label_add_row_count_of_full_three {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (free : BridgeFree (Before paths) 3) (sub : ∀ i, (kept i).Sublist (paths i))
    (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n)
    (eligible : ∀ {i x}, x ∈ kept i → sinkOf x = rowSink i ∧
      (x = rowSink i ∨ ∃ a, Before paths a x (rowSink i))) :
    (∑ i, (kept i).length) ≤ n + p := by
  classical
  let cells := pieceIncidences kept univ
  let internal (cell : Fin p × Fin n) :=
    rowSink cell.1 ∈ paths cell.1 ∧ cell.2 ≠ rowSink cell.1
  let inner := cells.filter internal
  let outer := cells.filter (fun cell => ¬ internal cell)
  have data {i : Fin p} {x : Fin n} (on : (i, x) ∈ cells) :
      x ∈ paths i ∧ sinkOf x = rowSink i ∧ (x = rowSink i ∨ ∃ a, Before paths a x (rowSink i)) := by
    have retained : x ∈ kept i := (mem_pieceIncidences.mp on).2
    exact ⟨(sub i).subset retained, eligible retained⟩
  have oneOuter {i : Fin p} {x y : Fin n} (xOn : (i, x) ∈ cells) (yOn : (i, y) ∈ cells)
      (outside : rowSink i ∉ paths i) (different : x ≠ y) : False := by
    have forbid {u v : Fin n} (uv : Before paths i u v)
        (uBefore : ∃ a, Before paths a u (rowSink i)) (vBefore : ∃ b, Before paths b v (rowSink i)) : False := by
      obtain ⟨a, au⟩ := uBefore
      obtain ⟨b, bv⟩ := vBefore
      have ia : i ≠ a := fun eq => outside (eq.symm ▸ au.2.1)
      have ib : i ≠ b := fun eq => outside (eq.symm ▸ bv.2.1)
      have ab : a ≠ b := by
        intro same
        subst b
        exact listBefore_ne uv (unique ia uv.1 au.1 uv.2.1 bv.1)
      exact (free (k := 1) (by decide)).false (threeListBridge ib ia.symm ab uv bv au)
    have strict {z : Fin n} (on : (i, z) ∈ cells) : ∃ a, Before paths a z (rowSink i) :=
      (data on).2.2.resolve_left fun same => outside (same ▸ (data on).1)
    rcases listBefore_total (data xOn).1 (data yOn).1 different with forward | backward
    · exact forbid forward (strict xOn) (strict yOn)
    · exact forbid backward (strict yOn) (strict xOn)
  have innerBound : inner.card ≤ n := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card_of_injOn (fun cell : Fin p × Fin n => cell.2)
        (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
        (by
          rintro ⟨i, x⟩ left ⟨j, y⟩ right equal
          change x = y at equal
          subst y
          obtain ⟨xi, iSink, _⟩ := data (mem_filter.mp left).1
          obtain ⟨xj, jSink, _⟩ := data (mem_filter.mp right).1
          have same : rowSink i = rowSink j := iSink.symm.trans jSink
          have sinkI : rowSink i ∈ paths i := (mem_filter.mp left).2.1
          have sinkJ : rowSink i ∈ paths j := same.symm ▸ (mem_filter.mp right).2.1
          by_contra distinct
          have ij : i ≠ j := fun eq => distinct (congrArg (fun r => (r, x)) eq)
          exact (mem_filter.mp left).2.2 (unique ij xi xj sinkI sinkJ)))
  have outerBound : outer.card ≤ p := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card_of_injOn (fun cell : Fin p × Fin n => cell.1)
        (t := (univ : Finset (Fin p))) (fun _ _ => mem_univ _)
        (by
          rintro ⟨i, x⟩ left ⟨j, y⟩ right equal
          change i = j at equal
          subst j
          by_contra distinct
          have xy : x ≠ y := fun eq => distinct (congrArg (fun w => (i, w)) eq)
          by_cases onRow : rowSink i ∈ paths i
          · have terminalX : x = rowSink i := not_not.mp (fun diff => (mem_filter.mp left).2 ⟨onRow, diff⟩)
            have terminalY : y = rowSink i := not_not.mp (fun diff => (mem_filter.mp right).2 ⟨onRow, diff⟩)
            exact xy (terminalX.trans terminalY.symm)
          · exact oneOuter (mem_filter.mp left).1 (mem_filter.mp right).1 onRow xy))
  have mass : cells.card = ∑ i, (kept i).length :=
    pieceIncidences_card (fun i => (sub i).nodup (simple i)) univ
  have union : inner ∪ outer = cells := by
    ext cell
    by_cases onRow : internal cell <;> simp [inner, outer, onRow]
  have disj : Disjoint inner outer := by
    refine disjoint_left.mpr fun cell first second => ?_
    exact (mem_filter.mp second).2 (mem_filter.mp first).2
  rw [← mass, ← union, card_union_of_disjoint disj]
  exact Nat.add_le_add innerBound outerBound

/-- The concrete strict successor-class construction has the same cap. -/
theorem successorClassRows_mass_le_label_add_row_count_of_full_three {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (free : BridgeFree (Before paths) 3) (sinkOf : Fin n → Fin n) (rowSink : Fin p → Fin n) :
    (∑ i, (successorClassRows paths sinkOf rowSink i).length) ≤ n + p := by
  classical
  refine successor_class_repair_mass_le_label_add_row_count_of_full_three paths _ simple
    (fun diff => unique diff) free (fun _ => List.filter_sublist) sinkOf rowSink ?_
  intro i x on
  obtain ⟨_, same, forward⟩ :
      x ∈ paths i ∧ sinkOf x = rowSink i ∧ ∃ a, Before paths a x (sinkOf x) := by
    simpa [successorClassRows] using on
  exact ⟨same, Or.inr (same ▸ forward)⟩

/-- No uniform retention factor follows from the one-successor-class
condition, even on regular full-free families of arbitrarily large density. -/
theorem exists_regular_fullFree_no_successor_class_mass_floor {k : ℕ} (three : 3 ≤ k) (r density : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin n → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) k ∧ listOutputAverageCaps paths ∧
      density * n < (∑ i, (paths i).length) ∧
      ∀ (kept : Fin n → List (Fin n)) (sinkOf rowSink : Fin n → Fin n),
        let pruned := removeOppositeIntersections paths
        (∀ i, (kept i).Sublist (pruned i)) →
        (∀ {i x}, x ∈ kept i → sinkOf x = rowSink i ∧
          (x = rowSink i ∨ ∃ a, Before pruned a x (rowSink i))) →
        r * (∑ i, (kept i).length) < ∑ i, (paths i).length := by
  classical
  obtain ⟨q, large, prime⟩ := Nat.exists_infinite_primes (max (2 * r) density + 1)
  let primeField : Fact q.Prime := ⟨prime⟩
  let n := q ^ k
  have nPos : 0 < n := pow_pos prime.pos _
  obtain ⟨paths, distinct, valid, freeAt, mass, _, caps⟩ :=
    prime_moment_full_rows q k ((by decide : 2 ≤ 3).trans three)
  have free : BridgeFree (Before paths) k := freeAt k (min_le_left _ _)
  have simple (i : Fin n) : (paths i).Nodup := (valid i).2.1
  have massEq : (∑ i, (paths i).length) = q * n := by
    rw [mass, pow_succ', show q ^ k = n from rfl]
  have dense : density * n < (∑ i, (paths i).length) := by
    rw [massEq]
    exact Nat.mul_lt_mul_of_pos_right (by have := le_max_right (2 * r) density; omega) nPos
  refine ⟨n, nPos, paths, distinct, fun i => ⟨(valid i).1, simple i⟩, free, caps, dense, ?_⟩
  intro kept sinkOf rowSink pruned sub eligible
  have prunedSimple (i : Fin n) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have prunedFull : BridgeFree (Before pruned) k := removeOppositeIntersections_fullFree simple free
  have prunedThree : BridgeFree (Before pruned) 3 := fun _ small => prunedFull (small.trans three)
  have bound := successor_class_repair_mass_le_label_add_row_count_of_full_three pruned kept prunedSimple
    (fun diff => removeOppositeIntersections_unique simple free.halfFree
      ((by decide : 2 ≤ 3).trans three) diff) prunedThree sub sinkOf rowSink (fun {_ _} => eligible)
  calc
    _ ≤ r * (n + n) := Nat.mul_le_mul_left _ bound
    _ = (2 * r) * n := by ring
    _ < q * n := Nat.mul_lt_mul_of_pos_right (by have := le_max_left (2 * r) density; omega) nPos
    _ = _ := massEq.symm

end OnlineReachabilityPreservers
