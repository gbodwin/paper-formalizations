import OnlineReachabilityPreservers.FrozenClippingMomentCleaning

/-! Original-average cleaning from clipping inside a smaller family. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- A smaller admissible family can pay the rounded peeling charges
for just its own support, using the caps of the starting instance. -/
theorem regularization_list_frozen_of_localized_sequential_loss
    {n p M a b k : ℕ} {half : Bool} (rows : Fin b → List (Fin a)) (simple : ∀ i, (rows i).Nodup)
    (allowed : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (va : a ≤ n) (pa : b ≤ p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin :
      let L := 4 * M / p
      let D := 4 * M / n
      let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
      charge + listLengthExcess rows L + listDegreeExcess (fun i => (rows i).take L) D <
        ∑ i, (rows i).length) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let L := 4 * M / p
  let D := 4 * M / n
  let K := ∑ i, (rows i).length
  let short (i : Fin b) := (rows i).take L
  let clipped := clipListDegrees short D
  let T := listLengthExcess rows L
  let E := listDegreeExcess short D
  let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
  have shortSub (i : Fin b) : (short i).Sublist (rows i) := List.take_sublist _ _
  have clipSub (i : Fin b) : (clipped i).Sublist (rows i) :=
    (clipListDegrees_sublist short D i).trans (shortSub i)
  have clipSimple (i : Fin b) : (clipped i).Nodup := (clipSub i).nodup (simple i)
  obtain ⟨degreeCap,degreeLoss⟩ := clipListDegrees_counts short D (fun i => (shortSub i).nodup (simple i))
  change (∑ i, (clipped i).length) + E = ∑ i, (short i).length at degreeLoss
  have pathLoss : (∑ i, (short i).length) + T = K := by
    unfold T K listLengthExcess
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (short i).length = min L (rows i).length from List.length_take]
    omega
  change charge + T + E < K at margin
  have clipMass : charge < ∑ i, (clipped i).length := by omega
  have clipUpper : (∑ i, (clipped i).length) ≤ M :=
    (sum_le_sum fun i _ => (clipSub i).length_le).trans upper
  have lenCap (i : Fin b) : (clipped i).length ≤ L :=
    (clipListDegrees_sublist short D i).length_le.trans (List.length_take.trans_le (min_le_left L _))
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle clipped clipSimple
    (localOrderAdmissible_of_sublist simple clipSub allowed) hn hp dense long lenCap
    (fun v => (degreeCap v).trans_le (min_le_left _ _)) clipUpper
    univ univ (by simpa using va) (by simpa using pa) ?_
  simpa only [card_univ,Fintype.card_fin,inter_univ,List.toFinset_card_of_nodup (clipSimple _)] using clipMass

/-- A smaller admissible family can pay the peeling charges for its own
support after clipping at the widths of the original instance. The loss
uses both ordered-pair counts on the smaller budgets. -/
theorem regularization_list_frozen_of_localized_clipping_moments
    {n p M a b k : ℕ} {half : Bool} (rows : Fin b → List (Fin a)) (simple : ∀ i, (rows i).Nodup)
    (allowed : localOrderAdmissible half k rows) (three : 3 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (va : a ≤ n) (pa : b ≤ p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (margin :
      let L := 4 * M / p
      let D := 4 * M / n
      let A := 4 * L - 2
      let B := 4 * D - 2
      let K := ∑ i, (rows i).length
      let K' := ∑ i, ((rows i).take L).length
      let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
      charge * A * B + 2 * (a * a - a) * B + (b * b - b + 2 * K') * A < K * A * B) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let L := 4 * M / p
  let D := 4 * M / n
  let A := 4 * L - 2
  let B := 4 * D - 2
  let K := ∑ i, (rows i).length
  let short (i : Fin b) := (rows i).take L
  let X := a * a - a
  let Y := b * b - b + 2 * ∑ i, (short i).length
  let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
  have free : HalfBridgeFree (Before rows) k := by
    cases half
    · exact (show BridgeFree (Before rows) k from allowed).halfFree
    · exact allowed
  have lpos : 0 < L := (four_average_width hp long).1
  have dpos : 0 < D := (four_average_width hn dense).1
  have abpos : 0 < A * B := Nat.mul_pos (by dsimp [A]; omega) (by dsimp [B]; omega)
  obtain ⟨pathBound,degreeBound⟩ := list_clipping_excess_le_of_moments rows simple free three lpos dpos
  let T := listLengthExcess rows L
  let E := listDegreeExcess short D
  change A * T ≤ 2 * X at pathBound
  change B * E ≤ Y at degreeBound
  change charge * A * B + 2 * X * B + Y * A < K * A * B at margin
  have room : charge + T + E < K := by
    apply (Nat.mul_lt_mul_left abpos).mp
    calc
      _ = charge * A * B + (A * T) * B + (B * E) * A := by ring
      _ ≤ charge * A * B + 2 * X * B + Y * A :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ pathBound) _)
          (Nat.mul_le_mul_right _ degreeBound)
      _ < K * A * B := margin
      _ = _ := by ring
  exact regularization_list_frozen_of_localized_sequential_loss rows simple allowed
    hn hp dense long va pa upper room

/-- An induced rectangle can certify cleaning using its own row and vertex
counts while all four caps still refer to the original family. -/
theorem regularization_list_frozen_of_rectangle_clipping_moments
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (three : 3 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (vertices : Finset (Fin n)) (selected : Finset (Fin p))
    (margin :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      let A := 4 * L - 2
      let B := 4 * D - 2
      let rows := restrictListPaths paths vertices selected
      let K := ∑ i, (rows i).length
      let K' := ∑ i, ((rows i).take L).length
      let a := vertices.card
      let b := selected.card
      let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
      charge * A * B + 2 * (a * a - a) * B + (b * b - b + 2 * K') * A < K * A * B) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  let rows := restrictListPaths paths vertices selected
  let labeled := relabelListPathsFin rows
  have rowsSimple (i : selected) : (rows i).Nodup := restrictListPath_nodup (simple i.val) vertices
  have rowsAllowed : localOrderAdmissible half k rows := by
    cases half
    · exact restrictListPaths_fullFree simple allowed vertices selected
    · exact restrictListPaths_halfFree simple allowed vertices selected
  obtain ⟨nodup,legal,mass,_,length⟩ := relabelListPathsFin_spec rows rowsSimple rowsAllowed
  have upper : (∑ i, (labeled i).length) ≤ M := by
    rw [mass]
    calc
      _ ≤ ∑ i : selected, (paths i.val).length := by
        apply sum_le_sum
        intro i _
        change (restrictListPath (paths i.val) vertices).length ≤ _
        rw [restrictListPath_length (simple i.val) vertices,← List.toFinset_card_of_nodup (simple i.val)]
        exact card_le_card inter_subset_left
      _ = ∑ i ∈ selected, (paths i).length := selected.sum_coe_sort (fun i => (paths i).length)
      _ ≤ M := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have prefixMass : (∑ i, ((labeled i).take L).length) = ∑ i, ((rows i).take L).length := by
    let iso := Fintype.orderIsoFinOfCardEq selected rfl
    calc
      _ = ∑ i, min L (rows (iso i)).length := by
        apply sum_congr rfl
        intro i _
        rw [List.length_take]
        exact congrArg (min L) (length i)
      _ = _ := by
        simpa only [List.length_take,OrderIso.coe_toEquiv] using Equiv.sum_comp iso.toEquiv (fun i => min L (rows i).length)
  refine regularization_list_frozen_of_localized_clipping_moments labeled nodup legal three hn hp
    dense long (by simpa using card_le_univ vertices) (by simpa using card_le_univ selected) upper ?_
  let D := 4 * M / n
  let A := 4 * L - 2
  let B := 4 * D - 2
  let a := Fintype.card vertices
  let b := Fintype.card selected
  let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
  change charge * A * B + 2 * (a * a - a) * B +
    (b * b - b + 2 * ∑ i, ((labeled i).take L).length) * A <
      (∑ i, (labeled i).length) * A * B
  rw [prefixMass]
  change charge * A * B + 2 * (a * a - a) * B +
    (b * b - b + 2 * ∑ i, ((rows i).take L).length) * A <
      (∑ i, (relabelListPathsFin rows i).length) * A * B
  rw [mass]
  simpa only [charge,a,b,Fintype.card_coe] using margin

/-- The original literal input permits a distinct nonempty witness
from the same induced rectangle criterion. -/
theorem regularization_list_frozen_distinct_of_rectangle_clipping_moments
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (three : 3 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (vertices : Finset (Fin n)) (selected : Finset (Fin p))
    (margin :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      let A := 4 * L - 2
      let B := 4 * D - 2
      let rows := restrictListPaths paths vertices selected
      let K := ∑ i, (rows i).length
      let K' := ∑ i, ((rows i).take L).length
      let a := vertices.card
      let b := selected.card
      let charge := ((M - 1) / (4 * n)) * a + ((M - 1) / (4 * p)) * b
      charge * A * B + 2 * (a * a - a) * B + (b * b - b + 2 * K') * A < K * A * B) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed (by omega) hn hp dense (by decide)
    (fun long => regularization_list_frozen_of_rectangle_clipping_moments paths
      (fun i => (valid i).2) allowed three hn hp dense long vertices selected margin)

end OnlineReachabilityPreservers
