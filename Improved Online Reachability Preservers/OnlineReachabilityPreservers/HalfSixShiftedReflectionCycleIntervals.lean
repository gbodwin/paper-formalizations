import OnlineReachabilityPreservers.HalfSixShiftedReflectionSelectedGraphDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- The attainable sums of independent integer intervals have no gaps. -/
theorem exists_int_sum_of_intervals {ι : Type*} (s : Finset ι) (lo hi : ι → ℤ) (total : ℤ)
    (valid : ∀ i ∈ s, lo i ≤ hi i) :
    (∃ value : ι → ℤ, (∀ i ∈ s, lo i ≤ value i ∧ value i ≤ hi i) ∧
      (∑ i ∈ s, value i) = total) ↔
      (∑ i ∈ s, lo i) ≤ total ∧ total ≤ ∑ i ∈ s, hi i := by
  constructor
  · rintro ⟨value, bounds, rfl⟩
    exact ⟨sum_le_sum fun i hit => (bounds i hit).1, sum_le_sum fun i hit => (bounds i hit).2⟩
  · classical
    induction s using Finset.induction_on generalizing total with
    | empty =>
      intro h
      simp only [sum_empty] at h ⊢
      exact ⟨fun _ => 0, by simp, le_antisymm h.1 h.2⟩
    | @insert i s fresh ih =>
      intro range
      rw [sum_insert fresh, sum_insert fresh] at range
      have bounds : lo i ≤ hi i := valid i (mem_insert_self _ _)
      have within : ∀ j ∈ s, lo j ≤ hi j := fun j hit => valid j (mem_insert_of_mem hit)
      have ordered : (∑ j ∈ s, lo j) ≤ ∑ j ∈ s, hi j := sum_le_sum within
      let picked := max (lo i) (total - ∑ j ∈ s, hi j)
      have pickLo : lo i ≤ picked := le_max_left _ _
      have pickHi : picked ≤ hi i := max_le bounds (by omega)
      have remainsHi : total - picked ≤ ∑ j ∈ s, hi j := by
        have := le_max_right (lo i) (total - ∑ j ∈ s, hi j)
        omega
      have remainsLo : (∑ j ∈ s, lo j) ≤ total - picked := by
        have : picked ≤ total - ∑ j ∈ s, lo j := max_le (by omega) (by omega)
        omega
      obtain ⟨rest, fits, exactSum⟩ := ih (total - picked) within ⟨remainsLo, remainsHi⟩
      refine ⟨Function.update rest i picked, ?_, ?_⟩
      · intro j hit
        rcases mem_insert.mp hit with rfl | inRest
        · simpa using And.intro pickLo pickHi
        · have different : j ≠ i := fun equal => fresh (equal ▸ inRest)
          simpa [Function.update_of_ne different] using fits j inRest
      · have same : (∑ j ∈ s, Function.update rest i picked j) = ∑ j ∈ s, rest j := by
          apply sum_congr rfl
          intro j hit
          have different : j ≠ i := fun equal => fresh (equal ▸ hit)
          exact Function.update_of_ne different _ _
        rw [sum_insert fresh, Function.update_self, same, exactSum]
        omega

/-- The successor differences of a cyclic sequence are exactly the sequences
whose sum is zero. -/
theorem exists_cycle_potential_iff_sum_eq_zero {A : Type*} [AddCommGroup A] {m : ℕ}
    (step : Fin (m+1) → A) :
    (∃ potential : Fin (m+1) → A, ∀ i, potential (i+1) - potential i = step i) ↔
      (∑ i, step i) = 0 := by
  constructor
  · rintro ⟨potential, rule⟩
    simp_rw [← rule]
    rw [sum_sub_distrib]
    let equi := Equiv.addRight (1 : Fin (m+1))
    have unchanged : (∑ i, potential (i+1)) = (∑ i, potential i) := by
      simpa [equi] using Equiv.sum_comp equi potential
    rw [unchanged, sub_self]
  · intro closed
    let stepAt (k : ℕ) := step ⟨k % (m+1), Nat.mod_lt _ (by omega)⟩
    have atVal (i : Fin (m+1)) : stepAt i.val = step i := by
      simp only [stepAt, Nat.mod_eq_of_lt i.isLt, Fin.eta]
    let potential (i : Fin (m+1)) := ∑ k ∈ range i.val, stepAt k
    refine ⟨potential, fun i => ?_⟩
    have sumClosed : (∑ k ∈ range (m+1), stepAt k) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [atVal] using closed
    have iNext : (i+1).val = (i.val+1) % (m+1) := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases before : i.val + 1 < m+1
    · simp only [potential, iNext, Nat.mod_eq_of_lt before, sum_range_succ, atVal]
      abel
    · have last : i.val + 1 = m+1 := by omega
      have total := sum_range_succ stepAt i.val
      rw [last, sumClosed, atVal] at total
      simp only [potential, iNext, last, Nat.mod_self, range_zero, sum_empty]
      rw [zero_sub]
      exact neg_eq_of_add_eq_zero_left (by simpa [add_comm] using total.symm)

/-- A cycle can realize increments in integer intervals modulo the cut width
exactly when the sum interval contains a multiple of the width. -/
theorem exists_modular_cycle_potential_iff_interval {L m : ℕ} (lo hi : Fin (m+1) → ℤ)
    (valid : ∀ i, lo i ≤ hi i) :
    (∃ potential : Fin (m+1) → ZMod L, ∀ i,
      ∃ increment : ℤ, lo i ≤ increment ∧ increment ≤ hi i ∧
        potential (i+1) - potential i = (increment : ZMod L)) ↔
      ∃ multiple : ℤ, (∑ i, lo i) ≤ (L : ℤ) * multiple ∧ (L : ℤ) * multiple ≤ ∑ i, hi i := by
  classical
  constructor
  · rintro ⟨potential, edges⟩
    choose increment left right rule using edges
    have cycle := (exists_cycle_potential_iff_sum_eq_zero fun i => (increment i : ZMod L)).mp
      ⟨potential, rule⟩
    rw [← Int.cast_sum] at cycle
    obtain ⟨multiple, equality⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cycle
    refine ⟨multiple, ?_⟩
    rw [← equality]
    exact ⟨sum_le_sum fun i _ => left i, sum_le_sum fun i _ => right i⟩
  · rintro ⟨multiple, interval⟩
    obtain ⟨increment, bounds, sumEq⟩ :=
      (exists_int_sum_of_intervals univ lo hi _ (fun i _ => valid i)).mpr interval
    have zero : (∑ i, (increment i : ZMod L)) = 0 := by
      rw [← Int.cast_sum, sumEq]
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    obtain ⟨potential, rule⟩ := (exists_cycle_potential_iff_sum_eq_zero _).mpr zero
    exact ⟨potential, fun i => ⟨increment i, (bounds i (mem_univ i)).1, (bounds i (mem_univ i)).2, rule i⟩⟩

/-- Bounds on the signed potential increment induced by a nonnegative
reflected center on one edge. The sign belongs to the receiving row. -/
def phaseCycleCenterInterval (nextSign : Bool) (lower upper : ℕ) : ℤ × ℤ :=
  if nextSign then (-(upper : ℤ) - 1, -(lower : ℤ) - 1)
  else ((lower : ℤ) + 1, (upper : ℤ) + 1)

private theorem phase_cycle_increment_iff {b : Bool} {lower upper : ℕ} {increment : ℤ} :
    (phaseCycleCenterInterval b lower upper).1 ≤ increment ∧
      increment ≤ (phaseCycleCenterInterval b lower upper).2 ↔
    ∃ center : ℕ, lower ≤ center ∧ center ≤ upper ∧
      increment = phaseSignedValue b (-(center : ℤ) - 1) := by
  cases b
  · simp only [phaseCycleCenterInterval, phaseSignedValue, Bool.false_eq_true, ite_false]
    constructor
    · intro bounds
      refine ⟨(increment - 1).toNat, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨center, low, high, rfl⟩
      omega
  · simp only [phaseCycleCenterInterval, phaseSignedValue, ite_true]
    constructor
    · intro bounds
      refine ⟨(-increment - 1).toNat, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨center, low, high, rfl⟩
      omega

private theorem phaseSignedValue_involutive {A : Type*} [AddCommGroup A] (sign : Bool) :
    Function.Involutive (phaseSignedValue (A := A) sign) := by
  cases sign <;> simp [phaseSignedValue, Function.Involutive]

private theorem phaseSignedValue_sub_of_ne {A : Type*} [AddCommGroup A] {a b : Bool}
    (apart : a ≠ b) (x y : A) :
    phaseSignedValue b y - phaseSignedValue a x = phaseSignedValue b (x + y) := by
  cases a <;> cases b <;> simp [phaseSignedValue] at apart ⊢ <;> abel

/-- Reflected edge centers can vary over a separate natural interval on
each cycle edge. Compatible cut origins exist exactly when the sum of
the signed increment intervals contains a multiple of the width. -/
theorem exists_phaseOrigins_cycle_centers_iff_interval {L m : ℕ} (positive : 0 < L)
    (sign : Fin (m+1) → Bool) (different : ∀ i, sign i ≠ sign (i+1))
    (lower upper : Fin (m+1) → ℕ) (valid : ∀ i, lower i ≤ upper i) :
    (∃ origin : Fin (m+1) → Fin L, ∃ center : Fin (m+1) → ℕ,
      ∀ i, lower i ≤ center i ∧ center i ≤ upper i ∧
        (↑(origin i).val : ZMod L) + ↑(origin (i+1)).val = -((center i : ZMod L) + 1)) ↔
      ∃ multiple : ℤ,
        (∑ i, (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).1) ≤ (L : ℤ) * multiple ∧
        (L : ℤ) * multiple ≤ ∑ i, (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).2 := by
  let : NeZero L := ⟨positive.ne'⟩
  let lo i := (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).1
  let hi i := (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).2
  have fits i : lo i ≤ hi i := by
    have selected := (phase_cycle_increment_iff (b := sign (i+1))
      (lower := lower i) (upper := upper i)).mpr ⟨lower i, le_rfl, valid i, rfl⟩
    exact selected.1.trans selected.2
  have castSigned (b : Bool) (x : ℕ) :
      ((phaseSignedValue b (-(x : ℤ) - 1) : ℤ) : ZMod L) =
        phaseSignedValue b (-((x : ZMod L) + 1)) := by
    cases b <;> simp only [phaseSignedValue, Bool.false_eq_true, ite_false, ite_true] <;>
      push_cast <;> abel
  change _ ↔ ∃ mul : ℤ, (∑ i, lo i) ≤ (L : ℤ) * mul ∧ (L : ℤ) * mul ≤ ∑ i, hi i
  rw [← exists_modular_cycle_potential_iff_interval lo hi fits]
  constructor
  · rintro ⟨origin, center, certified⟩
    refine ⟨fun i => phaseSignedValue (sign i) (↑(origin i).val : ZMod L), fun i => ?_⟩
    obtain ⟨low, high, rule⟩ := certified i
    let increment := phaseSignedValue (sign (i+1)) (-(center i : ℤ) - 1)
    have inside := (phase_cycle_increment_iff (increment := increment)).mpr ⟨center i, low, high, rfl⟩
    refine ⟨increment, inside.1, inside.2, ?_⟩
    rw [phaseSignedValue_sub_of_ne (different i), rule, castSigned]
  · rintro ⟨potential, edges⟩
    choose increment left right rule using edges
    have centerExists (i : Fin (m+1)) :=
      (phase_cycle_increment_iff (increment := increment i)).mp (And.intro (left i) (right i))
    choose center low high identifies using centerExists
    let label (i : Fin (m+1)) := phaseSignedValue (sign i) (potential i)
    refine ⟨fun i => ⟨(label i).val, (label i).val_lt⟩, center, fun i => ⟨low i, high i, ?_⟩⟩
    simp only [ZMod.natCast_zmod_val]
    have changeOfSign (j : Fin (m+1)) :
        potential j = phaseSignedValue (sign j) (label j) :=
      ((phaseSignedValue_involutive (sign j)) (potential j)).symm
    have value := rule i
    rw [changeOfSign (i+1), changeOfSign i, phaseSignedValue_sub_of_ne (different i),
      identifies i, castSigned] at value
    exact (phaseSignedValue_involutive _).injective value

/-- The least multiple of a positive width at or above the lower
endpoint tests whether the whole interval contains a multiple. -/
theorem exists_int_multiple_in_interval_iff {L lower upper : ℤ} (positive : 0 < L) :
    (∃ multiple : ℤ, lower ≤ L * multiple ∧ L * multiple ≤ upper) ↔
      lower + (-lower) % L ≤ upper := by
  constructor
  · rintro ⟨multiple, above, below⟩
    have quotient := Int.ediv_nonneg (sub_nonneg.mpr above) positive.le
    have product := mul_nonneg positive.le quotient
    have decompose := Int.emod_add_mul_ediv (L * multiple - lower) L
    rw [Int.mul_sub_emod_self_left] at decompose
    linarith only [decompose, product, below]
  · intro within
    have rem := Int.emod_add_mul_ediv (-lower) L
    have remNonneg := Int.emod_nonneg (-lower) positive.ne'
    refine ⟨-((-lower) / L), ?_, ?_⟩ <;> rw [mul_neg] <;> omega

local notation "Before" => SourceAudit.BeforeIn

/-- On a selected cycle, interval choices for the edge centers
give the conditional cleaner with a numerical cycle test. The
cycle indexing leaves the chronological order of the rows unchanged. -/
theorem regularization_list_output_average_half_six_of_cycle_center_intervals
    {n p m L D retention : ℕ} (rows : Fin (m+1) → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (selected : SimpleGraph (Fin (m+1))) (order : Fin (m+1) ≃ Fin (m+1))
    (cycle : ∀ i j, selected.Adj (order i) (order j) ↔ j = i+1 ∨ i = j+1)
    (T span : ℕ) (sign : Fin (m+1) → Bool) (different : ∀ i, sign i ≠ sign (i+1))
    (lower upper : Fin (m+1) → ℕ) (valid : ∀ i, lower i ≤ upper i)
    (near : ∀ i x, x ∈ rows (order i) → x ∈ rows (order (i+1)) →
      upper i ≤ (rows (order i)).idxOf x + (rows (order (i+1))).idxOf x + T ∧
        (rows (order i)).idxOf x + (rows (order (i+1))).idxOf x ≤ lower i + T)
    (compatible : let a := ∑ i, (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).1
      let b := ∑ i, (phaseCycleCenterInterval (sign (i+1)) (lower i) (upper i)).2
      a + (-a) % (L : ℤ) ≤ b)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedGraphRepairDebit rows selected L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have Lpos : (0 : ℤ) < L := by exact_mod_cast positive
  obtain ⟨origin, chosen, bounds⟩ := (exists_phaseOrigins_cycle_centers_iff_interval
    positive sign different lower upper valid).mpr
      ((exists_int_multiple_in_interval_iff Lpos).mpr compatible)
  let rowOrigin (i : Fin (m+1)) := origin (order.symm i)
  let rowSign (i : Fin (m+1)) := sign (order.symm i)
  let center (i j : Fin (m+1)) :=
    if order.symm j = order.symm i + 1 then chosen (order.symm i) else chosen (order.symm j)
  have signApart i j (edge : selected.Adj i j) : rowSign i ≠ rowSign j := by
    have positions := (cycle (order.symm i) (order.symm j)).mp (by simpa using edge)
    rcases positions with next | prev
    · simpa [rowSign, next] using different (order.symm i)
    · simpa [rowSign, prev] using (different (order.symm j)).symm
  have successorNear i j (next : order.symm j = order.symm i + 1) x
      (a : x ∈ rows i) (b : x ∈ rows j) :
      chosen (order.symm i) ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ chosen (order.symm i) + T := by
    have vertex : order (order.symm i + 1) = j := by rw [← next, order.apply_symm_apply]
    have localBounds := near (order.symm i) x
      (by simpa using a) (by simpa [vertex] using b)
    rw [order.apply_symm_apply, vertex] at localBounds
    exact ⟨(bounds _).2.1.trans localBounds.1,
      localBounds.2.trans (Nat.add_le_add_right (bounds _).1 T)⟩
  have edgeNear i j (edge : selected.Adj i j) x (a : x ∈ rows i) (b : x ∈ rows j) :
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T := by
    unfold center
    split
    · exact successorNear i j ‹_› x a b
    · have positions := (cycle (order.symm i) (order.symm j)).mp (by simpa using edge)
      exact add_comm ((rows i).idxOf x) ((rows j).idxOf x) ▸
        (successorNear j i (positions.resolve_left ‹_›) x b a)
  have edgeSum i j (edge : selected.Adj i j) :
      (↑(rowOrigin i).val : ZMod L) + ↑(rowOrigin j).val = -((center i j : ZMod L) + 1) := by
    unfold center rowOrigin
    split
    · simpa only [‹order.symm j = order.symm i + 1›] using (bounds (order.symm i)).2.2
    · have positions := (cycle (order.symm i) (order.symm j)).mp (by simpa using edge)
      rw [positions.resolve_left ‹_›, add_comm]
      exact (bounds (order.symm j)).2.2
  have closed := (exists_phaseLabels_with_edge_sums_iff selected rowSign
    (fun i j => -((center i j : ZMod L) + 1)) signApart).mp
      ⟨fun i => (↑(rowOrigin i).val : ZMod L), edgeSum⟩
  exact regularization_list_output_average_half_six_of_selected_graph_debit rows simple half positive
    selected T span rowSign center signApart edgeNear closed rowSupport mass degree debit


private abbrev paddedRows := reflectionFourCycleRows true

private theorem padded_no_overlap_triangle :
    ∀ a b r : Fin 4, a ≠ b → r ≠ a → r ≠ b →
      (∃ x : Fin 9, x ∈ paddedRows r ∧ x ∈ paddedRows a) →
      (∃ y : Fin 9, y ∈ paddedRows a ∧ y ∈ paddedRows b) →
      ¬ (∃ z : Fin 9, z ∈ paddedRows b ∧ z ∈ paddedRows r) := by
  decide +kernel

private theorem padded_no_corner (i : Fin 4) (x y : Fin 9) :
    ¬ ThreeBridgeCornerPairOn paddedRows i x y := by
  rintro ⟨bridge, _⟩
  exact padded_no_overlap_triangle (bridge.arc 0) (bridge.arc 1) bridge.river
    (fun same => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs same))
    (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
    ⟨bridge.vertex 0, bridge.riverStep.1, (bridge.arcStep 0).1⟩
    ⟨bridge.vertex 1, (bridge.arcStep 0).2.1, (bridge.arcStep 1).1⟩
    ⟨bridge.vertex 2, (bridge.arcStep 1).2.1, bridge.riverStep.2.1⟩

/-- The padded example does not admit exact reflected alignment at
width four. Allowing one unit of rank error gives a capped cleaner
retaining at least nine of the original seventeen incidences. -/
theorem reflectionFourCycleRows_padded_capped_cleaning :
    ∃ v ≤ 9, ∃ q ≤ 13, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      9 ≤ (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 17 ∧ listOutputAverageCaps clean := by
  let sign (i : Fin 4) := decide (i.val % 2 = 0)
  let lower : Fin 4 → ℕ := fun _ => 3
  let upper (i : Fin 4) := if i = 0 then 4 else 3
  have zeroLong : halfSixSignedLongCornerDebit paddedRows 4 0 = 0 := by
    unfold halfSixSignedLongCornerDebit
    apply sum_eq_zero
    rintro ⟨i, x, y⟩ on
    exact (padded_no_corner i x y (mem_filter.mp on).2.1).elim
  have zeroOff : (∑ pair ∈ (halfSixSignedOppositeCases paddedRows).filter
      (fun e => ¬ (halfSixOppositeComparisonGraph paddedRows).Adj e.1 e.2.1),
        halfSixOppositePairMarginalDebit paddedRows 4 pair) = 0 := by
    apply sum_eq_zero
    rintro ⟨i, j, x, y⟩ on
    obtain ⟨inCases, outside⟩ := mem_filter.mp on
    obtain ⟨apart, before, after⟩ := (mem_filter.mp inCases).2
    exact (outside ⟨apart, x, y, before, after⟩).elim
  have m : (∑ i : Fin 4, (paddedRows i).length) = 17 := by decide +kernel
  have boundDegree : ∀ x : Fin 9, (occurrences (fun i => (paddedRows i).toFinset) x).card ≤ 2 := by
    unfold occurrences
    decide +kernel
  obtain ⟨v, vf, q, qf, clean, simple, half, low, high, caps⟩ :=
    regularization_list_output_average_half_six_of_cycle_center_intervals
      (p := 13) (L := 4) (D := 2) (retention := 2) paddedRows
      (by decide +kernel) (reflectionFourCycleRows_halfFree true 6) (by decide)
      (halfSixOppositeComparisonGraph paddedRows) (Equiv.refl _) (reflectionFourCycleRows_graph true)
      1 0 sign (by decide +kernel) lower upper (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) boundDegree
      (by
        unfold halfSixSelectedGraphRepairDebit
        rw [zeroOff, zeroLong, m]
        norm_num)
  rw [m] at low high
  exact ⟨v, vf, q, qf, clean, simple, half, by omega, high, caps⟩

end OnlineReachabilityPreservers
