import OnlineReachabilityPreservers.HalfSixShiftPhaseBudget
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Charge an opposite crossing only when its reversal is in one block. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

private theorem card_phase_assignments_restricted {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (allowed : ∀ i, Finset (A i)) :
    (univ.filter fun f : ∀ i, A i => ∀ i, f i ∈ allowed i).card =
      ∏ i, (allowed i).card := by
  let choices := (univ : Finset (∀ i, A i)).filter fun f => ∀ i, f i ∈ allowed i
  have right : choices ≃ {f : ∀ i, A i // ∀ i, f i ∈ allowed i} :=
    Equiv.subtypeEquivRight (fun f => mem_filter_univ f)
  let split := right.trans Equiv.subtypePiEquivPi
  simpa only [choices, Fintype.card_coe, Fintype.card_pi] using Fintype.card_congr split

/-- Count assignments satisfying two restrictions on distinct coordinates,
without any nonemptiness assumption on the coordinate types. -/
theorem phase_assignment_pair_frequency {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)]
    {i j : I} (apart : i ≠ j) (left : Finset (A i)) (right : Finset (A j)) :
    (univ.filter fun f : ∀ k, A k => f i ∈ left ∧ f j ∈ right).card *
      (Fintype.card (A i)*Fintype.card (A j)) =
      Fintype.card (∀ k, A k)*(left.card*right.card) := by
  let allowed (k : I) : Finset (A k) :=
    if h : k = i then h.symm ▸ left else if h : k = j then h.symm ▸ right else univ
  have allowedLeft : allowed i = left := by simp [allowed]
  have allowedRight : allowed j = right := by simp [allowed, apart.symm]
  have equiv : (univ.filter fun f : ∀ k, A k => f i ∈ left ∧ f j ∈ right) =
      univ.filter fun f : ∀ k, A k => ∀ k, f k ∈ allowed k := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨inLeft,inRight⟩ k
      by_cases first : k = i
      · subst k
        rwa [allowedLeft]
      · by_cases second : k = j
        · subst k
          rwa [allowedRight]
        · simp [allowed, first, second]
    · intro all
      exact ⟨allowedLeft ▸ all i, allowedRight ▸ all j⟩
  let rest := ((univ : Finset I).erase i).erase j
  have jIn : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨apart.symm, mem_univ _⟩
  have split (c : I → ℕ) : (∏ k, c k) = c i*c j*(∏ k ∈ rest, c k) := by
    calc
      _ = c i*(∏ k ∈ (univ : Finset I).erase i, c k) :=
        (mul_prod_erase _ _ (mem_univ _)).symm
      _ = _ := by
        rw [← mul_prod_erase _ _ jIn, mul_assoc]
  rw [equiv, card_phase_assignments_restricted, Fintype.card_pi, split (fun k => (allowed k).card), split (fun k => Fintype.card (A k))]
  rw [allowedLeft, allowedRight]
  have tail : (∏ k ∈ rest, (allowed k).card) = ∏ k ∈ rest, Fintype.card (A k) := by
    apply prod_congr rfl
    intro k on
    have different := mem_erase.mp on
    have first := (mem_erase.mp different.2).1
    simp [allowed, different.1, first]
  rw [tail]
  ring

private theorem phase_assignment_single_frequency {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (i : I) (left : Finset (A i)) :
    (univ.filter fun f : ∀ k, A k => f i ∈ left).card * Fintype.card (A i) =
      Fintype.card (∀ k, A k)*left.card := by
  let allowed (k : I) : Finset (A k) := if h : k = i then h.symm ▸ left else univ
  have atI : allowed i = left := by simp [allowed]
  have equiv : (univ.filter fun f : ∀ k, A k => f i ∈ left) =
      univ.filter fun f : ∀ k, A k => ∀ k, f k ∈ allowed k := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro inside k
      by_cases same : k = i
      · subst k
        rwa [atI]
      · simp [allowed, same]
    · intro all
      exact atI ▸ all i
  have split (c : I → ℕ) : (∏ k, c k) = c i*(∏ k ∈ (univ : Finset I).erase i, c k) :=
    (mul_prod_erase _ _ (mem_univ _)).symm
  rw [equiv, card_phase_assignments_restricted, Fintype.card_pi, split (fun k => (allowed k).card),
    split (fun k => Fintype.card (A k)), atI]
  have tail : (∏ k ∈ (univ : Finset I).erase i, (allowed k).card) =
      ∏ k ∈ (univ : Finset I).erase i, Fintype.card (A k) := by
    apply prod_congr rfl
    intro k h
    simp [allowed,(mem_erase.mp h).1]
  rw [tail]
  ring

/-- The fraction of assignments realizing a predicate. -/
noncomputable def finitePhaseProbability (A : Type*) [Fintype A] (event : A → Prop) : ℚ :=
  ((univ.filter event).card : ℚ)/(Fintype.card A : ℚ)

theorem finitePhaseProbability_single {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : I) (left : A i → Prop) :
    finitePhaseProbability (∀ k, A k) (fun f => left (f i)) =
      finitePhaseProbability (A i) left := by
  have count := phase_assignment_single_frequency i (univ.filter left)
  simp only [mem_filter, mem_univ, true_and] at count
  unfold finitePhaseProbability
  have a : (0:ℚ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
  have b : (0:ℚ) < Fintype.card (∀ k, A k) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff (ne_of_gt b) (ne_of_gt a)).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm] using count :
    (univ.filter fun f : ∀ k, A k => left (f i)).card * Fintype.card (A i) =
      (univ.filter left).card * Fintype.card (∀ k, A k))

/-- Predicates on distinct coordinates have product probability under
independent uniform choices. -/
theorem finitePhaseProbability_pair {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {i j : I} (apart : i ≠ j) (left : A i → Prop) (right : A j → Prop) :
    finitePhaseProbability (∀ k, A k) (fun f => left (f i) ∧ right (f j)) =
      finitePhaseProbability (A i) left * finitePhaseProbability (A j) right := by
  have count := phase_assignment_pair_frequency apart (univ.filter left) (univ.filter right)
  simp only [mem_filter, mem_univ, true_and] at count
  unfold finitePhaseProbability
  rw [div_mul_div_comm]
  have a : (0:ℚ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
  have b : (0:ℚ) < Fintype.card (A j) := by exact_mod_cast Fintype.card_pos
  have c : (0:ℚ) < Fintype.card (∀ k, A k) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff (ne_of_gt c) (ne_of_gt (mul_pos a b))).mpr
  have rational := congrArg (fun k : ℕ => (k:ℚ)) count
  push_cast at rational
  convert rational.trans (mul_comm _ _) using 3
  congr 1
  ext f
  simp



local notation "Before" => SourceAudit.BeforeIn

private def rowPhaseCrosses {n r L : ℕ} (rows : Fin r → List (Fin n))
    (i : Fin r) (phase : Fin L) (x y : Fin n) : Prop :=
  ((rows i).idxOf x+phase.val)/L ≠ ((rows i).idxOf y+phase.val)/L

/-- Mark a first endpoint if a protected corner crosses, or if an
opposite comparison crosses while its reversal stays in one block. -/
noncomputable def halfSixJointPhaseMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    let i := cell.1
    let x := cell.2
    ∃ y, rowPhaseCrosses rows i (offset i) x y ∧
      (ThreeBridgeCornerPairOn rows i x y ∨
        (Before rows i x y ∧ ∃ q, i ≠ q ∧ Before rows q y x ∧
          ¬ rowPhaseCrosses rows q (offset q) y x))

theorem halfSixJointPhaseMask_covers {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) :
    ShiftedContiguousOppositeCover rows L (fun i => (offset i).val) (halfSixJointPhaseMask rows offset) ∧
    (∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+(offset i).val)/L ≠ ((rows i).idxOf y+(offset i).val)/L →
      (i,x) ∈ halfSixJointPhaseMask rows offset ∨ (i,y) ∈ halfSixJointPhaseMask rows offset) := by
  constructor
  · intro i q x y apart forward reverse crossing same
    exact Or.inl (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,forward.1⟩,
      y,crossing,Or.inr ⟨forward,q,apart,reverse,fun cut => cut same⟩⟩)
  · intro i x y corner crossing
    exact Or.inl (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,corner.before.1⟩,
      y,crossing,Or.inl corner⟩)

/-- The mean number of marked incidences over independently selected
permitted phases for all rows. -/
noncomputable def halfSixJointPhaseMean {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) : ℚ :=
  𝔼 offsets : (i : Fin r) → allowed i,
    ((halfSixJointPhaseMask rows (fun i => (offsets i).val)).card : ℚ)

theorem exists_halfSixJointPhaseMask_le_mean {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) (nonempty : ∀ i, (allowed i).Nonempty) :
    ∃ offset : Fin r → Fin L, (∀ i, offset i ∈ allowed i) ∧
      ((halfSixJointPhaseMask rows offset).card : ℚ) ≤ halfSixJointPhaseMean rows allowed := by
  let choices := (i : Fin r) → allowed i
  have inhabited : (univ : Finset choices).Nonempty :=
    ⟨fun i => ⟨(nonempty i).choose,(nonempty i).choose_spec⟩,mem_univ _⟩
  have mean : (𝔼 choice : choices,
      ((halfSixJointPhaseMask rows (fun i => (choice i).val)).card : ℚ)) ≤
      halfSixJointPhaseMean rows allowed := le_rfl
  obtain ⟨option,_,card⟩ := exists_le_of_expect_le inhabited mean
  exact ⟨fun i => (option i).val,fun i => (option i).property,card⟩

private noncomputable def halfSixCornerPhaseCases {n r : ℕ} (rows : Fin r → List (Fin n)) :
    Finset (Fin r × Fin n × Fin n) :=
  univ.filter fun c => ThreeBridgeCornerPairOn rows c.1 c.2.1 c.2.2

private noncomputable def halfSixOppositePhaseCases {n r : ℕ} (rows : Fin r → List (Fin n)) :
    Finset (Fin r × Fin r × Fin n × Fin n) :=
  univ.filter fun c => c.1 ≠ c.2.1 ∧ Before rows c.1 c.2.2.1 c.2.2.2 ∧
    Before rows c.2.1 c.2.2.2 c.2.2.1

private theorem halfSixJointPhaseMask_card_le_active_cases {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) :
    (halfSixJointPhaseMask rows offset).card ≤
      ((halfSixCornerPhaseCases rows).filter fun c =>
        rowPhaseCrosses rows c.1 (offset c.1) c.2.1 c.2.2).card +
      ((halfSixOppositePhaseCases rows).filter fun c =>
        rowPhaseCrosses rows c.1 (offset c.1) c.2.2.1 c.2.2.2 ∧
          ¬ rowPhaseCrosses rows c.2.1 (offset c.2.1) c.2.2.2 c.2.2.1).card := by
  let corners := halfSixCornerPhaseCases rows
  let opposites := halfSixOppositePhaseCases rows
  let corner (c : Fin r × Fin n × Fin n) :=
    rowPhaseCrosses rows c.1 (offset c.1) c.2.1 c.2.2
  let opposite (c : Fin r × Fin r × Fin n × Fin n) :=
    rowPhaseCrosses rows c.1 (offset c.1) c.2.2.1 c.2.2.2 ∧
      ¬ rowPhaseCrosses rows c.2.1 (offset c.2.1) c.2.2.2 c.2.2.1
  let C := (corners.filter fun c => corner c).image fun c => (c.1,c.2.1)
  let O := (opposites.filter fun c => opposite c).image fun c => (c.1,c.2.2.1)
  have inside : halfSixJointPhaseMask rows offset ⊆ C ∪ O := by
    intro cell on
    obtain ⟨i,x⟩ := cell
    obtain ⟨y,cross,clause⟩ := (mem_filter.mp on).2
    rcases clause with old | ⟨step,q,apart,reverse,live⟩
    · exact mem_union_left _ (mem_image.mpr
        ⟨(i,x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,old⟩,cross⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(i,q,x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,apart,step,reverse⟩,cross,live⟩,rfl⟩)
  exact (card_le_card inside).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- The sum of individual corner crossing probabilities and products
of forward crossing and reverse survival probabilities. -/
noncomputable def halfSixJointPhasePairBound {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) : ℚ :=
  (∑ c ∈ halfSixCornerPhaseCases rows,
    finitePhaseProbability (allowed c.1) (fun t => rowPhaseCrosses rows c.1 t.val c.2.1 c.2.2)) +
  ∑ c ∈ halfSixOppositePhaseCases rows,
    finitePhaseProbability (allowed c.1) (fun t => rowPhaseCrosses rows c.1 t.val c.2.2.1 c.2.2.2) *
    finitePhaseProbability (allowed c.2.1) (fun t => ¬ rowPhaseCrosses rows c.2.1 t.val c.2.2.2 c.2.2.1)

private theorem expect_card_filter_eq_sum_probability
    {C T : Type*} [Fintype T] (cases : Finset C) (active : C → T → Prop) :
    (𝔼 t : T, (((cases.filter fun c => active c t).card : ℕ) : ℚ)) =
      ∑ c ∈ cases, finitePhaseProbability T (active c) := by
  calc
    _ = 𝔼 t : T, ∑ c ∈ cases, (if active c t then 1 else 0 : ℚ) := by
      apply expect_congr rfl
      intro t _
      simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    _ = ∑ c ∈ cases, 𝔼 t : T, (if active c t then 1 else 0 : ℚ) :=
      expect_sum_comm univ cases _
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [Fintype.expect_eq_sum_div_card]
      unfold finitePhaseProbability
      simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

theorem halfSixJointPhaseMean_le_pair_bound {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) (nonempty : ∀ i, (allowed i).Nonempty) :
    halfSixJointPhaseMean rows allowed ≤ halfSixJointPhasePairBound rows allowed := by
  let inhabited (i : Fin r) : Nonempty (allowed i) :=
    ⟨⟨(nonempty i).choose,(nonempty i).choose_spec⟩⟩
  let T := (i : Fin r) → allowed i
  let corners := halfSixCornerPhaseCases rows
  let opposites := halfSixOppositePhaseCases rows
  let corner (c : Fin r × Fin n × Fin n) (t : T) :=
    rowPhaseCrosses rows c.1 (t c.1).val c.2.1 c.2.2
  let opposite (c : Fin r × Fin r × Fin n × Fin n) (t : T) :=
    rowPhaseCrosses rows c.1 (t c.1).val c.2.2.1 c.2.2.2 ∧
      ¬ rowPhaseCrosses rows c.2.1 (t c.2.1).val c.2.2.2 c.2.2.1
  have bound (t : T) :
      (halfSixJointPhaseMask rows (fun i => (t i).val)).card ≤
        (corners.filter fun c => corner c t).card + (opposites.filter fun c => opposite c t).card := by
    simpa only [corners,opposites,corner,opposite] using
      halfSixJointPhaseMask_card_le_active_cases rows (fun i => (t i).val)
  have oppMean :
      (𝔼 t : T, ((opposites.filter fun c => opposite c t).card : ℚ)) =
        ∑ c ∈ opposites, finitePhaseProbability T (opposite c) := by
    convert expect_card_filter_eq_sum_probability opposites opposite using 2
    congr 1
    congr 1
    ext c
    simp
  change (𝔼 t : T, ((halfSixJointPhaseMask rows (fun i => (t i).val)).card : ℚ)) ≤ _
  calc
    _ ≤ 𝔼 t : T, (((corners.filter fun c => corner c t).card : ℚ) +
        ((opposites.filter fun c => opposite c t).card : ℚ)) := by
      apply expect_le_expect
      intro t _
      exact_mod_cast bound t
    _ = _ := by
      rw [expect_add_distrib,
        expect_card_filter_eq_sum_probability corners corner,
        oppMean]
      unfold halfSixJointPhasePairBound
      congr 1
      · apply sum_congr rfl
        intro c _
        exact @finitePhaseProbability_single (Fin r) inferInstance inferInstance (fun i => ↥(allowed i))
          (fun i => inferInstance) inhabited c.1
          (fun t => rowPhaseCrosses rows c.1 t.val c.2.1 c.2.2)
      · apply sum_congr rfl
        intro c on
        have apart : c.1 ≠ c.2.1 := (mem_filter.mp on).2.1
        exact @finitePhaseProbability_pair (Fin r) inferInstance inferInstance (fun i => ↥(allowed i))
          (fun i => inferInstance) inhabited c.1 c.2.1 apart
          (fun t => rowPhaseCrosses rows c.1 t.val c.2.2.1 c.2.2.2)
          (fun t => ¬ rowPhaseCrosses rows c.2.1 t.val c.2.2.2 c.2.2.1)

/-- The joint average yields the indexed bound under the prescribed
row allowances, charging reversals only if they remain in one block. -/
theorem regularization_list_output_average_half_six_of_joint_phase_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhaseMean rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let allowed := halfSixBudgetedPhases (L := L) rows blocks
  obtain ⟨offset,permitted,card⟩ := exists_halfSixJointPhaseMask_le_mean rows allowed
    (halfSixBudgetedPhases_nonempty rows blocks positive minimum)
  let original := halfSixJointPhaseMask rows offset
  have slots : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ ∑ i, blocks i := by
    rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
    exact sum_le_sum fun i _ => (mem_filter.mp (permitted i)).2.2
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  apply regularization_list_output_average_half_six_of_shifted_contiguous_covers
    rows simple half (fun i => (offset i).val) positive (slots.trans countBound)
    vertices support degree original opposite corners
  have reduced : 16*(D*vertices.card + L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val)) ≤
      16*(D*vertices.card + L*(∑ i, blocks i)) :=
    Nat.mul_le_mul_left 16 (Nat.add_le_add_left (Nat.mul_le_mul_left L slots) _)
  have pay := (add_le_add (mul_le_mul_of_nonneg_left card (by norm_num : (0:ℚ) ≤ 64))
    (Nat.cast_le.mpr reduced)).trans chargeBudget
  exact_mod_cast pay


/-- The same joint mean gives distinct nonempty output. -/
theorem regularization_literal_output_average_half_six_of_joint_phase_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhaseMean rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_joint_phase_charge rows simple half
        positive blocks countBound minimum vertices support degree chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩


/-- The sum of individually computed phase probabilities suffices for
the indexed joint-phase cleaner. -/
theorem regularization_list_output_average_half_six_of_joint_phase_pair_bound
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhasePairBound rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_joint_phase_charge rows simple half
    positive blocks countBound minimum vertices support degree
  apply le_trans _ chargeBudget
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (halfSixJointPhaseMean_le_pair_bound rows _
        (halfSixBudgetedPhases_nonempty rows blocks positive minimum))
      (by norm_num : (0:ℚ) ≤ 64)) le_rfl


/-- The sum of individually computed phase probabilities suffices for
the distinct nonempty joint-phase cleaner. -/
theorem regularization_literal_output_average_half_six_of_joint_phase_pair_bound
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhasePairBound rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_literal_output_average_half_six_of_joint_phase_charge rows simple half
    hn hp positive blocks countBound minimum vertexMass dense pCap vertices support degree
  apply le_trans _ chargeBudget
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (halfSixJointPhaseMean_le_pair_bound rows _
        (halfSixBudgetedPhases_nonempty rows blocks positive minimum))
      (by norm_num : (0:ℚ) ≤ 64)) le_rfl

private theorem finitePhaseProbability_congr {T : Type*} [Fintype T] {p q : T → Prop}
    (same : ∀ x, p x ↔ q x) : finitePhaseProbability T p = finitePhaseProbability T q := by
  have equal : p = q := funext fun x => propext (same x)
  rw [equal]

private theorem finitePhaseProbability_false {T : Type*} [Fintype T] :
    finitePhaseProbability T (fun _ => False) = 0 := by
  simp [finitePhaseProbability]

private theorem phase_prod_event_count {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (localEvent : ∀ i, A i → Prop) :
    (univ.filter fun f : ∀ i, A i => ∀ i, localEvent i (f i)).card =
      ∏ i, (univ.filter (localEvent i)).card := by
  have eq : (univ.filter fun f : ∀ i, A i => ∀ i, localEvent i (f i)) =
      univ.filter fun f : ∀ i, A i => ∀ i, f i ∈ univ.filter (localEvent i) := by
    ext f
    simp
  rw [eq,card_phase_assignments_restricted]

/-- The probability of independent local conditions is the product of
their individual probabilities. -/
theorem finitePhaseProbability_forall {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (localEvent : ∀ i, A i → Prop) :
    finitePhaseProbability (∀ i, A i) (fun f => ∀ i, localEvent i (f i)) =
      ∏ i, finitePhaseProbability (A i) (localEvent i) := by
  unfold finitePhaseProbability
  rw [Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
  apply congrArg (fun x : ℚ => x / ∏ i, (Fintype.card (A i) : ℚ))
  rw [← Nat.cast_prod]
  have count := congrArg (fun n : ℕ => (n:ℚ)) (phase_prod_event_count localEvent)
  convert count using 2
  congr 1
  ext f
  simp

private theorem finitePhaseProbability_sum_fibers {T K : Type*} [Fintype T] [Fintype K]
    (event : T → Prop) (key : T → K) :
    finitePhaseProbability T event = ∑ k : K, finitePhaseProbability T (fun t => event t ∧ key t = k) := by
  unfold finitePhaseProbability
  rw [← sum_div]
  apply congrArg (fun x : ℚ => x / (Fintype.card T : ℚ))
  calc
    _ = ((∑ k : K, ((univ.filter event).filter (fun t => key t = k)).card : ℕ) : ℚ) :=
      congrArg (fun n : ℕ => (n:ℚ))
        (card_eq_sum_card_fiberwise (s := univ.filter event) (t := univ) (f := key) (by simp))
    _ = _ := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro k _
      congr 1
      congr 1
      ext t
      simp

private theorem finitePhaseProbability_singleton {T : Type*} [Fintype T] (t : T) :
    finitePhaseProbability T (fun x => x = t) = (1 : ℚ)/Fintype.card T := by
  have equal : (univ.filter fun x => x = t) = {t} := by
    ext x
    simp
  simp [finitePhaseProbability, equal]

/-- Fix one coordinate before testing the other coordinates. The
conditional product can then be averaged over the fixed coordinate. -/
theorem finitePhaseProbability_condition_on_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (i : I)
    (own : A i → Prop) (other : A i → ∀ j, A j → Prop) :
    finitePhaseProbability (∀ j, A j)
        (fun f => own (f i) ∧ ∀ j, j ≠ i → other (f i) j (f j)) =
      (∑ t : A i, if own t then
        ∏ j ∈ (univ : Finset I).erase i, finitePhaseProbability (A j) (other t j) else 0) /
        (Fintype.card (A i) : ℚ) := by
  rw [finitePhaseProbability_sum_fibers (key := fun f => f i), sum_div]
  apply sum_congr rfl
  intro t _
  by_cases permits : own t
  · rw [ite_eq_left permits]
    let event (j : I) (u : A j) : Prop :=
      if h : j = i then u = h.symm ▸ t else other t j u
    have atI (v : A i) : event i v ↔ v = t := by simp [event]
    have away (j : I) (v : A j) (different : j ≠ i) : event j v ↔ other t j v := by
      simp [event,different]
    have conditioned :
        finitePhaseProbability (∀ j, A j) (fun f =>
          (own (f i) ∧ ∀ j, j ≠ i → other (f i) j (f j)) ∧ f i = t) =
        finitePhaseProbability (∀ j, A j) (fun f => ∀ j, event j (f j)) := by
      apply finitePhaseProbability_congr
      intro f
      constructor
      · rintro ⟨⟨_,hs⟩,eq⟩ j
        by_cases same : j = i
        · subst j
          exact (atI _).mpr eq
        · exact (away j _ same).mpr (eq ▸ hs j same)
      · intro reached
        have eq := (atI _).mp (reached i)
        exact ⟨⟨eq.symm ▸ permits,fun j h => eq.symm ▸ (away j _ h).mp (reached j)⟩,eq⟩
    rw [conditioned, finitePhaseProbability_forall,
      ← mul_prod_erase _ _ (mem_univ i)]
    have ownFreq : finitePhaseProbability (A i) (event i) = (1 : ℚ)/Fintype.card (A i) :=
      (finitePhaseProbability_congr atI).trans (finitePhaseProbability_singleton t)
    rw [ownFreq]
    have others :
        (∏ j ∈ (univ : Finset I).erase i, finitePhaseProbability (A j) (event j)) =
        ∏ j ∈ (univ : Finset I).erase i, finitePhaseProbability (A j) (other t j) := by
      apply prod_congr rfl
      intro j hj
      exact finitePhaseProbability_congr fun v => away j v (mem_erase.mp hj).1
    rw [others]
    ring
  · rw [ite_eq_right permits]
    calc
      _ = finitePhaseProbability (∀ j, A j) (fun _ => False) := by
        apply finitePhaseProbability_congr
        intro f
        exact ⟨fun h => permits (h.2 ▸ h.1.1),False.elim⟩
      _ = _ := by rw [finitePhaseProbability_false, zero_div]

private theorem finitePhaseProbability_complement {T : Type*} [Fintype T] [Nonempty T]
    (event : T → Prop) : 1 - finitePhaseProbability T (fun t => ¬ event t) =
      finitePhaseProbability T event := by
  apply sub_eq_iff_eq_add.mpr
  unfold finitePhaseProbability
  rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not]
  exact (div_self (by exact_mod_cast Fintype.card_ne_zero)).symm

private def phaseCornerAbsent {n r L : ℕ} (rows : Fin r → List (Fin n))
    (i : Fin r) (x : Fin n) (t : Fin L) : Prop :=
  ¬ ∃ y, rowPhaseCrosses rows i t x y ∧ ThreeBridgeCornerPairOn rows i x y

private def phaseOppositeAbsent {n r L : ℕ} (rows : Fin r → List (Fin n))
    (i : Fin r) (x : Fin n) (t : Fin L) (j : Fin r) (u : Fin L) : Prop :=
  ¬ ∃ y, rowPhaseCrosses rows i t x y ∧ Before rows i x y ∧ Before rows j y x ∧
    ¬ rowPhaseCrosses rows j u y x

/-- Condition on the phase of a marked endpoint's row, and multiply the
probabilities that other rows supply no surviving reversal. -/
noncomputable def halfSixEndpointPhaseProbability {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) (i : Fin r) (x : Fin n) : ℚ :=
  1 - (∑ t : allowed i, if phaseCornerAbsent rows i x t.val then
    ∏ j ∈ (univ : Finset (Fin r)).erase i,
      finitePhaseProbability (allowed j) (fun u => phaseOppositeAbsent rows i x t.val j u.val)
    else 0)/(Fintype.card (allowed i))

/-- Sum conditional mark probabilities over the original incidences. -/
noncomputable def halfSixJointPhaseEndpointSum {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) : ℚ :=
  ∑ cell ∈ pieceIncidences rows univ, halfSixEndpointPhaseProbability rows allowed cell.1 cell.2

/-- The conditional probability formula gives the exact joint mean. -/
theorem halfSixJointPhaseMean_eq_endpoint_probabilities {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) (nonempty : ∀ i, (allowed i).Nonempty) :
    halfSixJointPhaseMean rows allowed = halfSixJointPhaseEndpointSum rows allowed := by
  let inhabited (i : Fin r) : Nonempty (allowed i) :=
    ⟨⟨(nonempty i).choose,(nonempty i).choose_spec⟩⟩
  let T := (i : Fin r) → allowed i
  let event (cell : Fin r × Fin n) (offset : T) :=
    ∃ y, rowPhaseCrosses rows cell.1 (offset cell.1).val cell.2 y ∧
      (ThreeBridgeCornerPairOn rows cell.1 cell.2 y ∨
        (Before rows cell.1 cell.2 y ∧ ∃ q, cell.1 ≠ q ∧ Before rows q y cell.2 ∧
          ¬ rowPhaseCrosses rows q (offset q).val y cell.2))
  have expand :
      halfSixJointPhaseMean rows allowed =
        𝔼 t : T, (((pieceIncidences rows univ).filter fun cell => event cell t).card : ℚ) := by
    unfold halfSixJointPhaseMean
    apply expect_congr rfl
    intro t _
    congr 1
  have endpointMean :
      (𝔼 t : T, (((pieceIncidences rows univ).filter fun cell => event cell t).card : ℚ)) =
        ∑ cell ∈ pieceIncidences rows univ, finitePhaseProbability T (event cell) := by
    convert expect_card_filter_eq_sum_probability (pieceIncidences rows univ) event using 2
    congr 1
    congr 1
    ext cell
    simp
  rw [expand,endpointMean]
  unfold halfSixJointPhaseEndpointSum
  have realization : Nonempty T := ⟨fun i => (inhabited i).some⟩
  apply sum_congr rfl
  intro cell _
  rcases cell with ⟨i,x⟩
  have absent : finitePhaseProbability T (fun t => ¬ event (i,x) t) =
      finitePhaseProbability T (fun t => phaseCornerAbsent rows i x (t i).val ∧
        ∀ j, j ≠ i → phaseOppositeAbsent rows i x (t i).val j (t j).val) := by
    apply finitePhaseProbability_congr
    intro t
    constructor
    · intro missing
      refine ⟨?_,?_⟩
      · rintro ⟨y,cross,corner⟩
        exact missing ⟨y,cross,Or.inl corner⟩
      · rintro j apart ⟨y,cross,forward,reverse,live⟩
        exact missing ⟨y,cross,Or.inr ⟨forward,j,apart.symm,reverse,live⟩⟩
    · rintro ⟨noCorner,noOpposite⟩ ⟨y,cross,old | ⟨forward,j,apart,reverse,live⟩⟩
      · exact noCorner ⟨y,cross,old⟩
      · exact noOpposite j apart.symm ⟨y,cross,forward,reverse,live⟩
  have conditioned := @finitePhaseProbability_condition_on_coordinate (Fin r)
    inferInstance inferInstance (fun j => ↥(allowed j)) (fun j => inferInstance) i
    (fun t => phaseCornerAbsent rows i x t.val)
    (fun t j u => phaseOppositeAbsent rows i x t.val j u.val)
  rw [← @finitePhaseProbability_complement T inferInstance realization (event (i,x)),
    absent, conditioned]
  rfl


/-- The exact sum of endpoint probabilities supplies the joint charge
for the indexed cleaner. -/
theorem regularization_list_output_average_half_six_of_joint_phase_endpoint_sum
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhaseEndpointSum rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_joint_phase_charge rows simple half positive blocks countBound minimum
    vertices support degree
  rw [halfSixJointPhaseMean_eq_endpoint_probabilities rows _
    (halfSixBudgetedPhases_nonempty rows blocks positive minimum)]
  exact chargeBudget

/-- The exact sum of endpoint probabilities supplies the joint charge
for the distinct nonempty cleaner. -/
theorem regularization_literal_output_average_half_six_of_joint_phase_endpoint_sum
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixJointPhaseEndpointSum rows (halfSixBudgetedPhases (L := L) rows blocks) +
        (16*(D*vertices.card + L*(∑ i, blocks i)) : ℕ) ≤ (63*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_literal_output_average_half_six_of_joint_phase_charge rows simple half hn hp positive blocks countBound minimum vertexMass dense pCap
    vertices support degree
  rw [halfSixJointPhaseMean_eq_endpoint_probabilities rows _
    (halfSixBudgetedPhases_nonempty rows blocks positive minimum)]
  exact chargeBudget

/-- Any positive slack in the exact endpoint charge can be used in the
indexed cleaner via a suitable retention denominator. -/
theorem regularization_list_output_average_half_six_of_joint_phase_endpoint_slack
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (retentionPos : 0 < retention)
    (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      4*(M:ℚ)+(retention:ℚ)*(4*halfSixJointPhaseEndpointSum rows
        (halfSixBudgetedPhases (L := L) rows blocks) + (D*vertices.card + L*(∑ i, blocks i) : ℕ)) ≤
        (4*retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let allowed := halfSixBudgetedPhases (L := L) rows blocks
  have nonempty := halfSixBudgetedPhases_nonempty rows blocks positive minimum
  obtain ⟨offset,permitted,card⟩ := exists_halfSixJointPhaseMask_le_mean rows allowed nonempty
  let original := halfSixJointPhaseMask rows offset
  have slots : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ ∑ i, blocks i := by
    rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
    exact sum_le_sum fun i _ => (mem_filter.mp (permitted i)).2.2
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  obtain ⟨v,vf,q,qf,clean,valid,legal,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_additive
      rows simple half (fun i => (offset i).val) positive (slots.trans countBound)
      vertices support degree original opposite corners
  let M := ∑ i, (rows i).length
  let C := ∑ i, (clean i).length
  let actual := 4*original.card+D*vertices.card+L*occupiedShiftedHalfSixBlockCount rows L
    (fun i => (offset i).val)
  have base : 4*(M:ℚ) ≤ 4*(C:ℚ) + (actual:ℚ) := by exact_mod_cast retained
  have source : (original.card:ℚ) ≤ halfSixJointPhaseEndpointSum rows allowed :=
    card.trans_eq (halfSixJointPhaseMean_eq_endpoint_probabilities rows allowed nonempty)
  have row : D*vertices.card + L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤
      D*vertices.card + L*(∑ i, blocks i) := Nat.add_le_add_left (Nat.mul_le_mul_left L slots) _
  have comparison : (actual:ℚ) ≤ 4*halfSixJointPhaseEndpointSum rows allowed +
      (D*vertices.card + L*(∑ i, blocks i) : ℕ) := by
    dsimp [actual]
    push_cast
    have bound := (Nat.cast_le (α := ℚ)).mpr row
    push_cast at bound
    linarith only [bound,source]
  have retentionReal : (0:ℚ) ≤ retention := (Nat.cast_pos.mpr retentionPos).le
  have scale := mul_le_mul_of_nonneg_left base retentionReal
  have scaleCharge := mul_le_mul_of_nonneg_left comparison retentionReal
  have numerical : 4*(M:ℚ) + (retention:ℚ)*(4*halfSixJointPhaseEndpointSum rows allowed +
      (D*vertices.card + L*(∑ i, blocks i) : ℕ)) ≤ 4*(retention:ℚ)*(M:ℚ) := by
    exact_mod_cast chargeBudget
  have enough : M ≤ retention*C := by
    exact_mod_cast (show (M:ℚ) ≤ (retention:ℚ)*(C:ℚ) by
      nlinarith only [scale,scaleCharge,numerical])
  exact ⟨v,vf,q,qf,clean,valid,legal,enough,within,caps⟩

/-- Any positive slack in the exact endpoint charge can be used in the
distinct nonempty cleaner via a suitable retention denominator. -/
theorem regularization_literal_output_average_half_six_of_joint_phase_endpoint_slack
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (retentionPos : 0 < retention)
    (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      4*(M:ℚ)+(retention:ℚ)*(4*halfSixJointPhaseEndpointSum rows
        (halfSixBudgetedPhases (L := L) rows blocks) + (D*vertices.card + L*(∑ i, blocks i) : ℕ)) ≤
        (4*retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_joint_phase_endpoint_slack rows simple half
        positive retentionPos blocks countBound minimum vertices support degree chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩


/-- Round each removal fee to an integer and use the exact endpoint
mean in the indexed joint-phase charge. -/
theorem regularization_list_output_average_half_six_of_joint_phase_endpoint_rounded
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (retentionPos : 0 < retention)
    (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(halfSixJointPhaseEndpointSum rows
        (halfSixBudgetedPhases (L := L) rows blocks) +
          (((D-1)/4)*vertices.card + ((L-1)/4)*(∑ i, blocks i) : ℕ)) ≤
        (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let allowed := halfSixBudgetedPhases (L := L) rows blocks
  have nonempty := halfSixBudgetedPhases_nonempty rows blocks positive minimum
  obtain ⟨offset,permitted,card⟩ := exists_halfSixJointPhaseMask_le_mean rows allowed nonempty
  let original := halfSixJointPhaseMask rows offset
  have slots : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ ∑ i, blocks i := by
    rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
    exact sum_le_sum fun i _ => (mem_filter.mp (permitted i)).2.2
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  obtain ⟨v,vf,q,qf,clean,valid,legal,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_rounded
      rows simple half (fun i => (offset i).val) positive (slots.trans countBound)
      vertices support degree original opposite corners
  let M := ∑ i, (rows i).length
  let C := ∑ i, (clean i).length
  let actual := original.card+((D-1)/4)*vertices.card+((L-1)/4)*occupiedShiftedHalfSixBlockCount rows L
    (fun i => (offset i).val)
  have base : (M:ℚ) ≤ (C:ℚ) + (actual:ℚ) := by exact_mod_cast retained
  have source : (original.card:ℚ) ≤ halfSixJointPhaseEndpointSum rows allowed :=
    card.trans_eq (halfSixJointPhaseMean_eq_endpoint_probabilities rows allowed nonempty)
  have row : ((D-1)/4)*vertices.card + ((L-1)/4)*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤
      ((D-1)/4)*vertices.card + ((L-1)/4)*(∑ i, blocks i) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left ((L-1)/4) slots) _
  have comparison : (actual:ℚ) ≤ halfSixJointPhaseEndpointSum rows allowed +
      (((D-1)/4)*vertices.card + ((L-1)/4)*(∑ i, blocks i) : ℕ) := by
    dsimp [actual]
    push_cast
    have bound := (Nat.cast_le (α := ℚ)).mpr row
    push_cast at bound
    linarith only [bound,source]
  have retentionReal : (0:ℚ) ≤ retention := (Nat.cast_pos.mpr retentionPos).le
  have scale := mul_le_mul_of_nonneg_left base retentionReal
  have scaleCharge := mul_le_mul_of_nonneg_left comparison retentionReal
  have numerical : (M:ℚ) + (retention:ℚ)*(halfSixJointPhaseEndpointSum rows allowed +
      (((D-1)/4)*vertices.card + ((L-1)/4)*(∑ i, blocks i) : ℕ)) ≤ (retention:ℚ)*(M:ℚ) := by
    exact_mod_cast chargeBudget
  have enough : M ≤ retention*C := by
    exact_mod_cast (show (M:ℚ) ≤ (retention:ℚ)*(C:ℚ) by
      nlinarith only [scale,scaleCharge,numerical])
  exact ⟨v,vf,q,qf,clean,valid,legal,enough,within,caps⟩


/-- Round each removal fee to an integer and use the exact endpoint
mean in the distinct nonempty joint-phase charge. -/
theorem regularization_literal_output_average_half_six_of_joint_phase_endpoint_rounded
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (retentionPos : 0 < retention)
    (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(halfSixJointPhaseEndpointSum rows
        (halfSixBudgetedPhases (L := L) rows blocks) +
          (((D-1)/4)*vertices.card + ((L-1)/4)*(∑ i, blocks i) : ℕ)) ≤
        (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_joint_phase_endpoint_rounded rows simple half
        positive retentionPos blocks countBound minimum vertices support degree chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The phase assignments whose jointly computed mask leaves at most
the prescribed number of occupied blocks. -/
noncomputable def halfSixSurvivingPhaseAssignments {n r : ℕ} (rows : Fin r → List (Fin n))
    (L p : ℕ) : Finset (Fin r → Fin L) :=
  univ.filter fun offset =>
    (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val)
      (halfSixJointPhaseMask rows offset)).card ≤ p

/-- The rounded charge on the supports of the masked family itself. -/
noncomputable def halfSixSurvivingPhaseCharge {n r L : ℕ} (rows : Fin r → List (Fin n))
    (D : ℕ) (offset : Fin r → Fin L) : ℕ :=
  let original := halfSixJointPhaseMask rows offset
  original.card +
    ((D-1)/4)*(maskedShiftedHalfSixVertices rows (L := L) (fun i => (offset i).val) original).card +
      ((L-1)/4)*(maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) original).card

/-- Averaging over feasible masked phase assignments alone suffices.
The unmasked split may use more than the row budget. -/
theorem regularization_list_output_average_half_six_of_surviving_phase_charge
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (retentionPos : 0 < retention)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (nonempty : (halfSixSurvivingPhaseAssignments rows L p).Nonempty)
    (chargeBudget : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let feasible := halfSixSurvivingPhaseAssignments rows L p
  have mean :
      (𝔼 offset ∈ feasible, (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤
        𝔼 offset ∈ feasible, (halfSixSurvivingPhaseCharge rows D offset : ℚ) := le_rfl
  obtain ⟨offset,fit,charged⟩ := exists_le_of_expect_le nonempty mean
  let original := halfSixJointPhaseMask rows offset
  obtain ⟨opposite,corners⟩ := halfSixJointPhaseMask_covers rows offset
  obtain ⟨v,vf,q,qf,clean,valid,legal,retained,within,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_surviving_support
      rows simple half (fun i => (offset i).val) positive original (mem_filter.mp fit).2
      (fun x => (maskedShiftedHalfSixBlocks_degree_le rows (fun i => (offset i).val) original x).trans (degree x))
      opposite corners
  let M := ∑ i, (rows i).length
  let C := ∑ i, (clean i).length
  have base : (M:ℚ) ≤ (C:ℚ) + (halfSixSurvivingPhaseCharge rows D offset : ℚ) := by
    exact_mod_cast retained
  have nonneg : (0:ℚ) ≤ retention := (Nat.cast_pos.mpr retentionPos).le
  have scale := mul_le_mul_of_nonneg_left base nonneg
  have scaleCharge := mul_le_mul_of_nonneg_left charged nonneg
  have numerical : (M:ℚ) + (retention:ℚ)*
      (𝔼 offsets ∈ feasible, (halfSixSurvivingPhaseCharge rows D offsets : ℚ)) ≤
        (retention:ℚ)*(M:ℚ) := by exact_mod_cast chargeBudget
  have enough : M ≤ retention*C := by
    exact_mod_cast (show (M:ℚ) ≤ (retention:ℚ)*(C:ℚ) by
      nlinarith only [scale,scaleCharge,numerical])
  exact ⟨v,vf,q,qf,clean,valid,legal,enough,within,caps⟩

/-- The surviving-support charge also gives a distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_surviving_phase_charge
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (positive : 0 < L) (retentionPos : 0 < retention)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (nonempty : (halfSixSurvivingPhaseAssignments rows L p).Nonempty)
    (chargeBudget : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ halfSixSurvivingPhaseAssignments rows L p,
        (halfSixSurvivingPhaseCharge rows D offset : ℚ)) ≤ (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*retention)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := retention) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_surviving_phase_charge rows simple half
        positive retentionPos degree nonempty chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩


/-- A rank-only upper bound for the sum of the joint mask sizes over
common phases. Aligned start residues give the exact one-way crossing
count for a reversed comparison. -/
noncomputable def halfSixCommonPhaseRankDebit {n r : ℕ}
    (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  let rank i x := (rows i).idxOf x
  (∑ c ∈ halfSixCornerPhaseCases rows, min L (rank c.1 c.2.2-rank c.1 c.2.1)) +
    ∑ c ∈ halfSixOppositePhaseCases rows,
      let a := rank c.1 c.2.2.1
      let b := rank c.1 c.2.2.2
      let u := rank c.2.1 c.2.2.2
      let v := rank c.2.1 c.2.2.1
      if a % L = u % L then min L (b-a)-min L (v-u)
      else min (min L (b-a)) (L-min L (v-u))

private theorem sum_filter_card_transpose {C T : Type*} [Fintype T]
    (cases : Finset C) (active : C → T → Prop) :
    (∑ t : T, (cases.filter fun c => active c t).card) =
      ∑ c ∈ cases, (univ.filter fun t => active c t).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Summing exact case counts removes the slack in the marginal rank
charge. An incidence can still be marked by multiple cases. -/
noncomputable def halfSixCommonPhaseExactPairDebit {n r : ℕ}
    (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  let rank i x := (rows i).idxOf x
  (∑ c ∈ halfSixCornerPhaseCases rows, min L (rank c.1 c.2.2-rank c.1 c.2.1)) +
    ∑ c ∈ halfSixOppositePhaseCases rows,
      commonPhaseCrossingOnlyCount L
        (rank c.1 c.2.2.1) (rank c.1 c.2.2.2) (rank c.2.1 c.2.2.2) (rank c.2.1 c.2.2.1)

/-- Counting active cases bounds the number of distinct marked
incidences, with both comparisons evaluated at the same offset. -/
theorem sum_halfSixJointPhaseMask_common_le_exact_pair_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) :
    (∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤
      halfSixCommonPhaseExactPairDebit rows L := by
  let corners := halfSixCornerPhaseCases rows
  let opposites := halfSixOppositePhaseCases rows
  let corner (c : Fin r × Fin n × Fin n) (s : Fin L) :=
    rowPhaseCrosses rows c.1 s c.2.1 c.2.2
  let opposite (c : Fin r × Fin r × Fin n × Fin n) (s : Fin L) :=
    rowPhaseCrosses rows c.1 s c.2.2.1 c.2.2.2 ∧
      ¬ rowPhaseCrosses rows c.2.1 s c.2.2.2 c.2.2.1
  have bound (s : Fin L) :
      (halfSixJointPhaseMask rows (fun _ => s)).card ≤
        (corners.filter fun c => corner c s).card + (opposites.filter fun c => opposite c s).card := by
    simpa only [corners,opposites,corner,opposite] using
      halfSixJointPhaseMask_card_le_active_cases rows (fun _ => s)
  calc
    _ ≤ ∑ s : Fin L, ((corners.filter fun c => corner c s).card + (opposites.filter fun c => opposite c s).card) :=
      sum_le_sum fun s _ => bound s
    _ = (∑ c ∈ corners, (univ.filter fun s => corner c s).card) +
        (∑ c ∈ opposites, (univ.filter fun s => opposite c s).card) := by
      rw [sum_add_distrib]
      congr 1
      · exact sum_filter_card_transpose corners corner
      · convert sum_filter_card_transpose opposites opposite using 1 <;>
          apply sum_congr rfl <;>
          intro _ _ <;>
          apply congrArg Finset.card <;>
          ext _ <;>
          simp
    _ ≤ _ := by
      unfold halfSixCommonPhaseExactPairDebit
      apply Nat.add_le_add
      · apply sum_le_sum
        intro c on
        have valid : ThreeBridgeCornerPairOn rows c.1 c.2.1 c.2.2 := (mem_filter.mp on).2
        have order := valid.before.2.2.le
        have cases : (univ.filter fun s => corner c s) =
            (univ.filter fun s : Fin L =>
              ((rows c.1).idxOf c.2.1+s.val)/L ≠ ((rows c.1).idxOf c.2.2+s.val)/L) := by
          ext s
          constructor
          · intro hit
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2⟩
          · intro hit
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2⟩
        rw [cases]
        exact (phasedComparison_crossing_count positive order).le
      · apply sum_le_sum
        intro c on
        obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
        simpa only [opposite,rowPhaseCrosses,not_not] using
          (phasedComparison_crossing_only_count (L := L) positive
            (show (rows c.1).idxOf c.2.2.1 ≤ (rows c.1).idxOf c.2.2.2 from forward.2.2.le)
            (show (rows c.2.1).idxOf c.2.2.2 ≤ (rows c.2.1).idxOf c.2.2.1 from reverse.2.2.le)).le

/-- Exact common-phase case counts give a bound at least as tight as
the marginal charge. -/
theorem halfSixCommonPhaseExactPairDebit_le_rank_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) :
    halfSixCommonPhaseExactPairDebit rows L ≤ halfSixCommonPhaseRankDebit rows L := by
  unfold halfSixCommonPhaseExactPairDebit halfSixCommonPhaseRankDebit
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro c on
  obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
  have first := forward.2.2.le
  have second := reverse.2.2.le
  rw [← phasedComparison_crossing_only_count positive first second]
  exact phasedComparison_crossing_only_count_le positive first second

/-- The marginal rank charge also bounds the common-phase mask. -/
theorem sum_halfSixJointPhaseMask_common_le_rank_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) :
    (∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) ≤
      halfSixCommonPhaseRankDebit rows L := by
  exact (sum_halfSixJointPhaseMask_common_le_exact_pair_debit rows positive).trans
    (halfSixCommonPhaseExactPairDebit_le_rank_debit rows positive)

/-- The row offset from one common phase and a fixed row origin. -/
def shiftedCommonHalfSixPhase {r L : ℕ} (origin : Fin r → Fin L)
    (common : Fin L) (i : Fin r) : Fin L :=
  ⟨((common.val+(origin i).val)%L), Nat.mod_lt _ (Nat.zero_lt_of_lt common.isLt)⟩

theorem shiftedCommonHalfSixPhase_zero {r L : ℕ} (positive : 0 < L) (s : Fin L) :
    shiftedCommonHalfSixPhase (fun _ : Fin r => ⟨0,positive⟩) s = fun _ => s := by
  funext i
  apply Fin.ext
  simp [shiftedCommonHalfSixPhase,Nat.mod_eq_of_lt s.isLt]

private theorem comparison_crosses_at_rotated_rank {a b L : ℕ}
    (positive : 0 < L) (o s : Fin L) :
    (a+(s.val+o.val)%L)/L ≠ (b+(s.val+o.val)%L)/L ↔
      (a+o.val+s.val)/L ≠ (b+o.val+s.val)/L := by
  have addPeriodic (x : ℕ) : x+(s.val+o.val) =
      x+(s.val+o.val)%L + L*((s.val+o.val)/L) := by
    have split := Nat.mod_add_div (s.val+o.val) L
    omega
  have rank (x : ℕ) : x+o.val+s.val =
      x+(s.val+o.val)%L + L*((s.val+o.val)/L) := by
    rw [Nat.add_right_comm, Nat.add_assoc, addPeriodic]
  rw [rank a,rank b,Nat.add_mul_div_left _ _ positive,Nat.add_mul_div_left _ _ positive]
  omega

private noncomputable def halfSixEndpointResiduesAtOrigins {n r : ℕ}
    (rows : Fin r → List (Fin n)) (L : ℕ) (origin : Fin r → ℕ) (cell : Fin r × Fin n) : Finset ℕ :=
  let i := cell.1
  let x := cell.2
  let rank j v := (rows j).idxOf v+origin j
  let corners := univ.filter fun y => ThreeBridgeCornerPairOn rows i x y
  let reverses := univ.filter fun qy : Fin r × Fin n =>
    i ≠ qy.1 ∧ Before rows i x qy.2 ∧ Before rows qy.1 qy.2 x
  (corners.biUnion fun y => Ico (L-min L (rank i y-rank i x)) L) ∪
    reverses.biUnion fun qy =>
      commonPhaseCrossingOnlyResidues L (rank i x) (rank i qy.2) (rank qy.1 qy.2) (rank qy.1 x)

/-- For one incidence, union the residue intervals that would mark it.
All intervals use the rank of that incidence as the common start. -/
noncomputable def halfSixCommonPhaseEndpointResidues {n r : ℕ}
    (rows : Fin r → List (Fin n)) (L : ℕ) (cell : Fin r × Fin n) : Finset ℕ :=
  halfSixEndpointResiduesAtOrigins rows L (fun _ => 0) cell

/-- Translate the comparison ranks by the fixed row origins before
taking the union of the intervals at one incidence. -/
noncomputable def halfSixRotatedEndpointResidues {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (cell : Fin r × Fin n) : Finset ℕ :=
  halfSixEndpointResiduesAtOrigins rows L (fun i => (origin i).val) cell

private theorem halfSixEndpointResiduesAtOrigins_lt {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → ℕ) (cell : Fin r × Fin n) {x : ℕ}
    (on : x ∈ halfSixEndpointResiduesAtOrigins rows L origin cell) : x < L := by
  rcases mem_union.mp on with corner | reverse
  · obtain ⟨_,_,span⟩ := mem_biUnion.mp corner
    exact (mem_Ico.mp span).2
  · obtain ⟨_,_,span⟩ := mem_biUnion.mp reverse
    exact commonPhaseCrossingOnlyResidues_lt span

theorem halfSixCommonPhaseEndpointResidues_lt {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (cell : Fin r × Fin n) {x : ℕ}
    (on : x ∈ halfSixCommonPhaseEndpointResidues rows L cell) : x < L :=
  halfSixEndpointResiduesAtOrigins_lt rows (fun _ => 0) cell on

theorem mem_halfSixJointPhaseMask_rotated_iff_residue {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (origin : Fin r → Fin L) (s : Fin L)
    (cell : Fin r × Fin n) (present : cell ∈ pieceIncidences rows univ) :
    cell ∈ halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s) ↔
      ((rows cell.1).idxOf cell.2+(origin cell.1).val+s.val)%L ∈ halfSixRotatedEndpointResidues rows origin cell := by
  obtain ⟨i,x⟩ := cell
  let rank j v := (rows j).idxOf v+(origin j).val
  have crossAt (j : Fin r) (u v : Fin n) :
      ((rows j).idxOf u+(shiftedCommonHalfSixPhase origin s j).val)/L ≠
      ((rows j).idxOf v+(shiftedCommonHalfSixPhase origin s j).val)/L ↔
      (rank j u+s.val)/L ≠ (rank j v+s.val)/L :=
    comparison_crosses_at_rotated_rank positive (origin j) s
  have order (j : Fin r) (u v : Fin n) (step : Before rows j u v) : rank j u ≤ rank j v :=
    Nat.add_le_add_right step.2.2.le _
  constructor
  · intro marked
    obtain ⟨y,cross,reason⟩ := (mem_filter.mp marked).2
    rcases reason with corner | ⟨step,q,apart,reverse,stays⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,corner⟩,
        (phasedComparison_crosses_iff_mem_residues positive (order i x y corner.before) s).mp
          ((crossAt i x y).mp cross)⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(q,y),mem_filter.mpr ⟨mem_univ _,apart,step,reverse⟩,
        (phasedComparison_crossing_only_iff_mem_residues positive (order i x y step) (order q y x reverse) s).mp
          ⟨(crossAt i x y).mp cross,not_ne_iff.mp ((crossAt q y x).not.mp stays)⟩⟩)
  · intro residue
    apply mem_filter.mpr
    refine ⟨present,?_⟩
    rcases mem_union.mp residue with left | right
    · obtain ⟨y,reason,inside⟩ := mem_biUnion.mp left
      have corner := (mem_filter.mp reason).2
      exact ⟨y,(crossAt i x y).mpr
        ((phasedComparison_crosses_iff_mem_residues positive (order i x y corner.before) s).mpr inside),
        Or.inl corner⟩
    · obtain ⟨⟨q,y⟩,reason,inside⟩ := mem_biUnion.mp right
      obtain ⟨apart,step,reverse⟩ := (mem_filter.mp reason).2
      have steps := (phasedComparison_crossing_only_iff_mem_residues
        positive (order i x y step) (order q y x reverse) s).mpr inside
      exact ⟨y,(crossAt i x y).mpr steps.1,Or.inr ⟨step,q,apart,reverse,
        (crossAt q y x).not.mpr (not_ne_iff.mpr steps.2)⟩⟩

theorem mem_halfSixJointPhaseMask_common_iff_residue {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (s : Fin L) (cell : Fin r × Fin n)
    (present : cell ∈ pieceIncidences rows univ) :
    cell ∈ halfSixJointPhaseMask rows (fun _ => s) ↔
      ((rows cell.1).idxOf cell.2+s.val)%L ∈ halfSixCommonPhaseEndpointResidues rows L cell := by
  simpa only [shiftedCommonHalfSixPhase_zero positive, Nat.add_zero,
    halfSixRotatedEndpointResidues, halfSixCommonPhaseEndpointResidues] using
    (mem_halfSixJointPhaseMask_rotated_iff_residue rows positive
      (fun _ => ⟨0,positive⟩) s cell present)

/-- Sum the number of marked residues once per original incidence. -/
noncomputable def halfSixCommonPhaseEndpointDebit {n r : ℕ}
    (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  ∑ cell ∈ pieceIncidences rows univ, (halfSixCommonPhaseEndpointResidues rows L cell).card

/-- Sum the sizes of the rotated residue unions once per incidence. -/
noncomputable def halfSixRotatedEndpointDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) : ℕ :=
  ∑ cell ∈ pieceIncidences rows univ, (halfSixRotatedEndpointResidues rows origin cell).card

theorem sum_halfSixJointPhaseMask_rotated_eq_endpoint_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (origin : Fin r → Fin L) :
    (∑ s : Fin L, (halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)).card) =
      halfSixRotatedEndpointDebit rows origin := by
  let active (cell : Fin r × Fin n) (s : Fin L) :=
    cell ∈ halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s)
  have masked (s : Fin L) : halfSixJointPhaseMask rows (shiftedCommonHalfSixPhase origin s) =
      (pieceIncidences rows univ).filter (fun cell => active cell s) := by
    ext cell
    constructor
    · intro hit
      exact mem_filter.mpr ⟨(mem_filter.mp hit).1,hit⟩
    · intro hit
      exact (mem_filter.mp hit).2
  calc
    _ = ∑ cell ∈ pieceIncidences rows univ, (univ.filter fun s => active cell s).card := by
      simp_rw [masked]
      convert sum_filter_card_transpose (pieceIncidences rows univ) active using 1 <;>
        apply sum_congr rfl <;>
        intro _ _ <;>
        apply congrArg Finset.card <;>
        ext _ <;>
        simp
    _ = _ := by
      unfold halfSixRotatedEndpointDebit
      apply sum_congr rfl
      intro cell present
      have phases : (univ.filter fun s => active cell s) = univ.filter fun s : Fin L =>
          ((rows cell.1).idxOf cell.2+(origin cell.1).val+s.val)%L ∈ halfSixRotatedEndpointResidues rows origin cell := by
        ext s
        constructor
        · intro hit
          exact mem_filter.mpr ⟨mem_univ _,
            (mem_halfSixJointPhaseMask_rotated_iff_residue rows positive origin s cell present).mp (mem_filter.mp hit).2⟩
        · intro hit
          exact mem_filter.mpr ⟨mem_univ _,
            (mem_halfSixJointPhaseMask_rotated_iff_residue rows positive origin s cell present).mpr (mem_filter.mp hit).2⟩
      rw [phases]
      exact card_common_phases_with_residue_in _ positive _
        (fun _ => halfSixEndpointResiduesAtOrigins_lt rows (fun i => (origin i).val) cell)

/-- Unions inside each incidence remove all duplicate charges. The
comparison residues recover the exact total size of the common masks. -/
theorem sum_halfSixJointPhaseMask_common_eq_endpoint_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) :
    (∑ s : Fin L, (halfSixJointPhaseMask rows (fun _ => s)).card) =
      halfSixCommonPhaseEndpointDebit rows L := by
  simpa only [shiftedCommonHalfSixPhase_zero positive, halfSixRotatedEndpointDebit,
    halfSixCommonPhaseEndpointDebit, halfSixRotatedEndpointResidues, halfSixCommonPhaseEndpointResidues] using
    (sum_halfSixJointPhaseMask_rotated_eq_endpoint_debit rows positive
      (fun _ => ⟨0,positive⟩))

/-- Comparing the sums isolates the repeated incidence charges in
the exact case-count bound. -/
theorem halfSixCommonPhaseEndpointDebit_le_exact_pair_debit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) :
    halfSixCommonPhaseEndpointDebit rows L ≤ halfSixCommonPhaseExactPairDebit rows L := by
  rw [← sum_halfSixJointPhaseMask_common_eq_endpoint_debit rows positive]
  exact sum_halfSixJointPhaseMask_common_le_exact_pair_debit rows positive


private def shiftedGroupRowPhase {L : ℕ} (fixed s : Fin L) : Fin L :=
  ⟨(fixed.val+s.val)%L,Nat.mod_lt _ (Nat.zero_lt_of_lt fixed.isLt)⟩

/-- Keep prescribed relative origins inside a group of rows while
allowing the entire group to translate together. -/
def groupedHalfSixPhase {r c L : ℕ} (fixed : Fin r → Fin L)
    (group : Fin r → Fin c) (offset : Fin c → Fin L) (i : Fin r) : Fin L :=
  shiftedGroupRowPhase (fixed i) (offset (group i))

private def groupPhaseCrosses {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (i : Fin r) (s : Fin L) (x y : Fin n) : Prop :=
  rowPhaseCrosses rows i (shiftedGroupRowPhase (fixed i) s) x y

/-- The mean mask size under independent translations of row groups. -/
noncomputable def halfSixGroupedPhaseMean {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℚ :=
  𝔼 offset : Fin c → Fin L, ((halfSixJointPhaseMask rows (groupedHalfSixPhase fixed group offset)).card : ℚ)

/-- Sum individual crossing probabilities for corners and joint
crossing-survival probabilities for opposites. The two phases in an
opposite case are shared within a group and independent across groups. -/
noncomputable def halfSixGroupedPhasePairBound {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℚ :=
  (∑ e ∈ halfSixCornerPhaseCases rows,
    finitePhaseProbability (Fin L) (fun s => groupPhaseCrosses rows fixed e.1 s e.2.1 e.2.2)) +
    ∑ e ∈ halfSixOppositePhaseCases rows,
      if group e.1 = group e.2.1 then
        finitePhaseProbability (Fin L) (fun s =>
          groupPhaseCrosses rows fixed e.1 s e.2.2.1 e.2.2.2 ∧
            ¬groupPhaseCrosses rows fixed e.2.1 s e.2.2.2 e.2.2.1)
      else
        finitePhaseProbability (Fin L) (fun s => groupPhaseCrosses rows fixed e.1 s e.2.2.1 e.2.2.2) *
          finitePhaseProbability (Fin L) (fun s => ¬groupPhaseCrosses rows fixed e.2.1 s e.2.2.2 e.2.2.1)

theorem halfSixGroupedPhaseMean_le_pair_bound {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) (positive : 0 < L) :
    halfSixGroupedPhaseMean rows fixed group ≤ halfSixGroupedPhasePairBound rows fixed group := by
  let inhabited (_ : Fin c) : Nonempty (Fin L) := ⟨⟨0,positive⟩⟩
  let T := Fin c → Fin L
  let corners := halfSixCornerPhaseCases rows
  let opposites := halfSixOppositePhaseCases rows
  let corner (e : Fin r × Fin n × Fin n) (t : T) :=
    groupPhaseCrosses rows fixed e.1 (t (group e.1)) e.2.1 e.2.2
  let opposite (e : Fin r × Fin r × Fin n × Fin n) (t : T) :=
    groupPhaseCrosses rows fixed e.1 (t (group e.1)) e.2.2.1 e.2.2.2 ∧
      ¬ groupPhaseCrosses rows fixed e.2.1 (t (group e.2.1)) e.2.2.2 e.2.2.1
  have bound (t : T) :
      (halfSixJointPhaseMask rows (groupedHalfSixPhase fixed group t)).card ≤
        (corners.filter fun e => corner e t).card + (opposites.filter fun e => opposite e t).card := by
    convert halfSixJointPhaseMask_card_le_active_cases rows (groupedHalfSixPhase fixed group t) using 1
    congr 1
  have oppositeMean :
      (𝔼 t : T, ((opposites.filter fun e => opposite e t).card : ℚ)) =
        ∑ e ∈ opposites, finitePhaseProbability T (opposite e) := by
    convert expect_card_filter_eq_sum_probability opposites opposite using 2
    congr 1
    congr 1
    ext e
    simp
  change (𝔼 t : T, ((halfSixJointPhaseMask rows (groupedHalfSixPhase fixed group t)).card : ℚ)) ≤ _
  calc
    _ ≤ 𝔼 t : T, (((corners.filter fun e => corner e t).card : ℚ) +
        ((opposites.filter fun e => opposite e t).card : ℚ)) := by
      apply expect_le_expect
      intro t _
      exact_mod_cast bound t
    _ = _ := by
      rw [expect_add_distrib, expect_card_filter_eq_sum_probability corners corner, oppositeMean]
      unfold halfSixGroupedPhasePairBound
      congr 1
      · apply sum_congr rfl
        intro e _
        exact @finitePhaseProbability_single (Fin c) inferInstance inferInstance (fun _ => Fin L)
          (fun _ => inferInstance) inhabited (group e.1)
          (fun s => groupPhaseCrosses rows fixed e.1 s e.2.1 e.2.2)
      · apply sum_congr rfl
        intro e _
        by_cases together : group e.1 = group e.2.1
        · rw [ite_eq_left together]
          have shared (t : T) : opposite e t =
              (groupPhaseCrosses rows fixed e.1 (t (group e.1)) e.2.2.1 e.2.2.2 ∧
                ¬ groupPhaseCrosses rows fixed e.2.1 (t (group e.1)) e.2.2.2 e.2.2.1) := by
            dsimp only [opposite]
            rw [← together]
          rw [funext shared]
          exact @finitePhaseProbability_single (Fin c) inferInstance inferInstance (fun _ => Fin L)
            (fun _ => inferInstance) inhabited (group e.1) (fun s =>
              groupPhaseCrosses rows fixed e.1 s e.2.2.1 e.2.2.2 ∧
                ¬ groupPhaseCrosses rows fixed e.2.1 s e.2.2.2 e.2.2.1)
        · rw [ite_eq_right together]
          exact @finitePhaseProbability_pair (Fin c) inferInstance inferInstance (fun _ => Fin L)
            (fun _ => inferInstance) inhabited _ _ together
              (fun s => groupPhaseCrosses rows fixed e.1 s e.2.2.1 e.2.2.2)
              (fun s => ¬groupPhaseCrosses rows fixed e.2.1 s e.2.2.2 e.2.2.1)

private theorem groupPhaseCrosses_iff_shifted_rank {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) (i : Fin r) (s : Fin L) (x y : Fin n) :
    groupPhaseCrosses rows fixed i s x y ↔
      ((rows i).idxOf x+(fixed i).val+s.val)/L ≠ ((rows i).idxOf y+(fixed i).val+s.val)/L := by
  simpa only [groupPhaseCrosses,rowPhaseCrosses,shiftedGroupRowPhase,Nat.add_comm s.val (fixed i).val] using
    (comparison_crosses_at_rotated_rank (a := (rows i).idxOf x) (b := (rows i).idxOf y)
      positive (fixed i) s)

private theorem card_groupPhaseCrosses {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i : Fin r} {x y : Fin n} (before : Before rows i x y) :
    (univ.filter fun s => groupPhaseCrosses rows fixed i s x y).card =
      min L ((rows i).idxOf y-(rows i).idxOf x) := by
  let a := (rows i).idxOf x
  let b := (rows i).idxOf y
  let o := (fixed i).val
  have count := phasedComparison_crossing_count (a := a+o) (b := b+o) positive
    (Nat.add_le_add_right before.2.2.le o)
  change _ = min L (b-a)
  rw [← Nat.add_sub_add_right b o a, ← count]
  apply congrArg Finset.card
  ext s
  simp only [mem_filter,mem_univ,true_and]
  exact groupPhaseCrosses_iff_shifted_rank rows fixed positive i s x y

private theorem card_groupPhaseSurvives {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i : Fin r} {x y : Fin n} (before : Before rows i x y) :
    (univ.filter fun s => ¬groupPhaseCrosses rows fixed i s x y).card =
      L-min L ((rows i).idxOf y-(rows i).idxOf x) := by
  let crossed := univ.filter fun s => groupPhaseCrosses rows fixed i s x y
  have complement : (univ.filter fun s => ¬groupPhaseCrosses rows fixed i s x y) =
      univ \ crossed := by
    ext s
    simp [crossed]
  rw [complement,card_sdiff_of_subset (subset_univ crossed),card_univ,Fintype.card_fin]
  rw [show crossed.card = _ from card_groupPhaseCrosses rows fixed positive before]

private theorem card_groupPhaseCrosses_only {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i j : Fin r} {x y : Fin n}
    (forward : Before rows i x y) (reverse : Before rows j y x) :
    (univ.filter fun s => groupPhaseCrosses rows fixed i s x y ∧ ¬groupPhaseCrosses rows fixed j s y x).card =
      commonPhaseCrossingOnlyCount L ((rows i).idxOf x+(fixed i).val) ((rows i).idxOf y+(fixed i).val)
        ((rows j).idxOf y+(fixed j).val) ((rows j).idxOf x+(fixed j).val) := by
  rw [← phasedComparison_crossing_only_count positive (Nat.add_le_add_right forward.2.2.le (fixed i).val)
    (Nat.add_le_add_right reverse.2.2.le (fixed j).val)]
  apply congrArg Finset.card
  ext s
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr (groupPhaseCrosses_iff_shifted_rank rows fixed positive i s x y)
    ((groupPhaseCrosses_iff_shifted_rank rows fixed positive j s y x).not.trans not_ne_iff)

private theorem finitePhaseProbability_eq_of_count {L : ℕ}
    (event : Fin L → Prop) (decideEvent : DecidablePred event) (count : ℕ)
    (eq : (@Finset.filter (Fin L) event decideEvent univ).card = count) :
    finitePhaseProbability (Fin L) event = (count:ℚ)/L := by
  have filters : @Finset.filter (Fin L) event (fun s => Classical.propDecidable (event s)) univ =
      @Finset.filter (Fin L) event decideEvent univ := by
    ext s
    simp only [mem_filter,mem_univ,true_and]
  have counts := (congrArg Finset.card filters).trans eq
  unfold finitePhaseProbability
  rw [Fintype.card_fin]
  exact congrArg (fun n : ℕ => (n:ℚ)/L) counts

private theorem probability_groupPhaseCrosses {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i : Fin r} {x y : Fin n} (step : Before rows i x y) :
    finitePhaseProbability (Fin L) (fun s => groupPhaseCrosses rows fixed i s x y) =
      ((min L ((rows i).idxOf y-(rows i).idxOf x) : ℕ):ℚ)/L :=
  finitePhaseProbability_eq_of_count _ _ _ (card_groupPhaseCrosses rows fixed positive step)

private theorem probability_groupPhaseSurvives {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i : Fin r} {x y : Fin n} (step : Before rows i x y) :
    finitePhaseProbability (Fin L) (fun s => ¬groupPhaseCrosses rows fixed i s x y) =
      ((L-min L ((rows i).idxOf y-(rows i).idxOf x) : ℕ):ℚ)/L :=
  finitePhaseProbability_eq_of_count _ _ _ (card_groupPhaseSurvives rows fixed positive step)

private theorem probability_groupPhaseCrosses_only {n r L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (positive : 0 < L) {i j : Fin r} {x y : Fin n}
    (forward : Before rows i x y) (reverse : Before rows j y x) :
    finitePhaseProbability (Fin L) (fun s => groupPhaseCrosses rows fixed i s x y ∧ ¬groupPhaseCrosses rows fixed j s y x) =
      (commonPhaseCrossingOnlyCount L ((rows i).idxOf x+(fixed i).val) ((rows i).idxOf y+(fixed i).val)
        ((rows j).idxOf y+(fixed j).val) ((rows j).idxOf x+(fixed j).val):ℚ)/L :=
  finitePhaseProbability_eq_of_count _ _ _ (card_groupPhaseCrosses_only rows fixed positive forward reverse)

/-- Count pairs by translated rank intervals within a group and by
the product of marginal phase counts across groups. The result is
scaled by the square of the width. -/
noncomputable def halfSixGroupedRankPairDebit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℕ :=
  let rank i x := (rows i).idxOf x
  L*(∑ e ∈ halfSixCornerPhaseCases rows, min L (rank e.1 e.2.2-rank e.1 e.2.1)) +
    ∑ e ∈ halfSixOppositePhaseCases rows,
      let a := rank e.1 e.2.2.1
      let b := rank e.1 e.2.2.2
      let u := rank e.2.1 e.2.2.2
      let v := rank e.2.1 e.2.2.1
      if group e.1 = group e.2.1 then
        L*commonPhaseCrossingOnlyCount L (a+(fixed e.1).val) (b+(fixed e.1).val)
          (u+(fixed e.2.1).val) (v+(fixed e.2.1).val)
      else min L (b-a)*(L-min L (v-u))

theorem halfSixGroupedPhasePairBound_eq_rank_debit {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (positive : 0 < L) :
    halfSixGroupedPhasePairBound rows fixed group =
      (halfSixGroupedRankPairDebit rows fixed group : ℚ)/((L:ℚ)*L) := by
  have Lnz : (L : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positive)
  unfold halfSixGroupedPhasePairBound halfSixGroupedRankPairDebit
  rw [Nat.cast_add, add_div]
  congr 1
  · rw [Nat.cast_mul, Nat.cast_sum]
    have counts :
        (∑ e ∈ halfSixCornerPhaseCases rows,
          finitePhaseProbability (Fin L) (fun s => groupPhaseCrosses rows fixed e.1 s e.2.1 e.2.2)) =
        (∑ e ∈ halfSixCornerPhaseCases rows,
          ((min L ((rows e.1).idxOf e.2.2-(rows e.1).idxOf e.2.1) : ℕ):ℚ))/L := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro e on
      exact probability_groupPhaseCrosses rows fixed positive ((mem_filter.mp on).2.before)
    rw [counts]
    field_simp
  · rw [Nat.cast_sum, Finset.sum_div]
    apply sum_congr rfl
    intro e on
    obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
    by_cases same : group e.1 = group e.2.1
    · rw [ite_eq_left same,ite_eq_left same,probability_groupPhaseCrosses_only rows fixed positive forward reverse,Nat.cast_mul]
      field_simp
    · rw [ite_eq_right same,ite_eq_right same,probability_groupPhaseCrosses rows fixed positive forward,
        probability_groupPhaseSurvives rows fixed positive reverse,Nat.cast_mul]
      field_simp

theorem halfSixGroupedPhaseMean_le_rank_debit {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (positive : 0 < L) :
    halfSixGroupedPhaseMean rows fixed group ≤
      (halfSixGroupedRankPairDebit rows fixed group : ℚ)/((L:ℚ)*L) := by
  rw [← halfSixGroupedPhasePairBound_eq_rank_debit rows fixed group positive]
  exact halfSixGroupedPhaseMean_le_pair_bound rows fixed group positive


/-- A reverse comparison pair in one group of rows. -/
def HalfSixWithinGroupOppositePair {n r c : ℕ} (rows : Fin r → List (Fin n))
    (group : Fin r → Fin c) (i j : Fin r) (x y : Fin n) : Prop :=
  group i = group j ∧ i ≠ j ∧ Before rows i x y ∧ Before rows j y x

/-- Within each group, both comparisons have the same translated
starting residue and the same clipped span. -/
def HalfSixGroupedOppositeStartsAligned {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) : Prop :=
  ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    ((rows i).idxOf x+(fixed i).val)%L = ((rows j).idxOf y+(fixed j).val)%L ∧
    min L ((rows i).idxOf y-(rows i).idxOf x) = min L ((rows j).idxOf x-(rows j).idxOf y)

/-- The case debit that excludes opposite pairs belonging to one
group. The corner term and the cross-group marginal terms remain. -/
noncomputable def halfSixCrossGroupRankPairDebit {n r c : ℕ}
    (rows : Fin r → List (Fin n)) (group : Fin r → Fin c) (L : ℕ) : ℕ :=
  let rank i x := (rows i).idxOf x
  L*(∑ e ∈ halfSixCornerPhaseCases rows, min L (rank e.1 e.2.2-rank e.1 e.2.1)) +
    ∑ e ∈ (halfSixOppositePhaseCases rows).filter (fun e => group e.1 ≠ group e.2.1),
      min L (rank e.1 e.2.2.2-rank e.1 e.2.2.1) *
        (L-min L (rank e.2.1 e.2.2.1-rank e.2.1 e.2.2.2))

theorem halfSixGroupedRankPairDebit_eq_cross_group_of_alignment {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) (aligned : HalfSixGroupedOppositeStartsAligned rows fixed group) :
    halfSixGroupedRankPairDebit rows fixed group = halfSixCrossGroupRankPairDebit rows group L := by
  unfold halfSixGroupedRankPairDebit halfSixCrossGroupRankPairDebit
  dsimp only
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro e on
  obtain ⟨different,forward,reverse⟩ := (mem_filter.mp on).2
  by_cases same : group e.1 = group e.2.1
  · obtain ⟨starts,spans⟩ := aligned e.1 e.2.1 e.2.2.1 e.2.2.2 ⟨same,different,forward,reverse⟩
    have first := Nat.add_le_add_right forward.2.2.le (fixed e.1).val
    have second := Nat.add_le_add_right reverse.2.2.le (fixed e.2.1).val
    have count := (phasedComparison_crossing_only_count positive first second).symm.trans
      (phasedComparison_crossing_only_count_of_equal_start_residue positive first second starts)
    rw [Nat.add_sub_add_right,Nat.add_sub_add_right,spans,Nat.sub_self] at count
    simp [same,count]
  · rw [ite_eq_right same,ite_eq_left same]

/-- Any relative translation costs at least the excess of forward
crossing phases over reverse crossing phases. -/
theorem span_difference_le_commonPhaseCrossingOnlyCount
    {L a b c d : ℕ} (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d) :
    min L (b-a)-min L (d-c) ≤ commonPhaseCrossingOnlyCount L a b c d := by
  let F := univ.filter fun s : Fin L => (a+s.val)/L ≠ (b+s.val)/L
  let R := univ.filter fun s : Fin L => (c+s.val)/L ≠ (d+s.val)/L
  have subset : F ⊆ (F \ R) ∪ R := by
    intro s hit
    by_cases inside : s ∈ R
    · exact mem_union_right _ inside
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hit,inside⟩)
  have sum := (card_le_card subset).trans (card_union_le (F \ R) R)
  have Fcard : F.card = min L (b-a) := phasedComparison_crossing_count positive forward
  have Rcard : R.card = min L (d-c) := phasedComparison_crossing_count positive reverse
  have form :
      (univ.filter fun s : Fin L => (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L) =
        F \ R := by
    ext s
    simp only [F,R,mem_filter,mem_univ,true_and,mem_sdiff,not_not]
  have loss := phasedComparison_crossing_only_count positive forward reverse
  rw [form] at loss
  rw [Fcard,Rcard,loss] at sum
  omega

/-- Aligning the starting residues attains the minimum possible
one-way crossing count for the prescribed two rank spans. -/
theorem commonPhaseCrossingOnlyCount_eq_span_difference_of_alignment
    {L a b c d : ℕ} (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d)
    (residue : a%L = c%L) :
    commonPhaseCrossingOnlyCount L a b c d = min L (b-a)-min L (d-c) :=
  (phasedComparison_crossing_only_count positive forward reverse).symm.trans
    (phasedComparison_crossing_only_count_of_equal_start_residue positive forward reverse residue)

/-- If either comparison crosses at every phase, its starting
residue has no effect on the one-way crossing count. -/
theorem commonPhaseCrossingOnlyCount_eq_span_difference_of_saturation
    {L a b c d : ℕ} (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d)
    (saturated : L ≤ b-a ∨ L ≤ d-c) :
    commonPhaseCrossingOnlyCount L a b c d = min L (b-a)-min L (d-c) := by
  apply Nat.le_antisymm _ (span_difference_le_commonPhaseCrossingOnlyCount positive forward reverse)
  have bound := phasedComparison_crossing_only_count_le positive forward reverse
  rw [phasedComparison_crossing_only_count positive forward reverse] at bound
  rcases saturated with wide | wide
  · rw [min_eq_left wide]
    split at bound <;> omega
  · rw [min_eq_left wide, Nat.sub_eq_zero_of_le (min_le_left _ _)]
    rw [min_eq_left wide, Nat.sub_self, _root_.min_zero] at bound
    split at bound <;> omega

/-- The pairwise lower bound for a fixed grouping. Within a group
each ordered reversal costs at least the excess of its clipped
forward span over its clipped reverse span. -/
noncomputable def halfSixGroupedSpanDifferenceDebit {n r c : ℕ}
    (rows : Fin r → List (Fin n)) (group : Fin r → Fin c) (L : ℕ) : ℕ :=
  halfSixCrossGroupRankPairDebit rows group L +
    L*(∑ e ∈ (halfSixOppositePhaseCases rows).filter (fun e => group e.1 = group e.2.1),
      (min L ((rows e.1).idxOf e.2.2.2-(rows e.1).idxOf e.2.2.1) -
        min L ((rows e.2.1).idxOf e.2.2.1-(rows e.2.1).idxOf e.2.2.2)))

private theorem halfSixGroupedSpanDifferenceDebit_eq_sum {n r c : ℕ}
    (rows : Fin r → List (Fin n)) (group : Fin r → Fin c) (L : ℕ) :
    halfSixGroupedSpanDifferenceDebit rows group L =
      L*(∑ e ∈ halfSixCornerPhaseCases rows, min L ((rows e.1).idxOf e.2.2-(rows e.1).idxOf e.2.1)) +
        ∑ e ∈ halfSixOppositePhaseCases rows,
          let forward := min L ((rows e.1).idxOf e.2.2.2-(rows e.1).idxOf e.2.2.1)
          let reverse := min L ((rows e.2.1).idxOf e.2.2.1-(rows e.2.1).idxOf e.2.2.2)
          if group e.1 = group e.2.1 then L*(forward-reverse) else forward*(L-reverse) := by
  unfold halfSixGroupedSpanDifferenceDebit halfSixCrossGroupRankPairDebit
  dsimp only
  rw [add_assoc]
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases same : group e.1 = group e.2.1 <;> simp [same]

theorem halfSixGroupedSpanDifferenceDebit_le_rank_pair_debit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    halfSixGroupedSpanDifferenceDebit rows group L ≤ halfSixGroupedRankPairDebit rows fixed group := by
  rw [halfSixGroupedSpanDifferenceDebit_eq_sum]
  unfold halfSixGroupedRankPairDebit
  dsimp only
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro e on
  obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
  by_cases same : group e.1 = group e.2.1
  · rw [ite_eq_left same, ite_eq_left same]
    apply Nat.mul_le_mul_left
    have bound := span_difference_le_commonPhaseCrossingOnlyCount positive
      (Nat.add_le_add_right forward.2.2.le (fixed e.1).val)
      (Nat.add_le_add_right reverse.2.2.le (fixed e.2.1).val)
    simpa only [Nat.add_sub_add_right] using bound
  · rw [ite_eq_right same, ite_eq_right same]

/-- Origins only need to align reversal pairs having two spans
strictly shorter than the width. -/
def HalfSixShortOppositeStartsAligned {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) : Prop :=
  ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    (rows i).idxOf y-(rows i).idxOf x < L →
    (rows j).idxOf x-(rows j).idxOf y < L →
    ((rows i).idxOf x+(fixed i).val)%L = ((rows j).idxOf y+(fixed j).val)%L

theorem halfSixGroupedRankPairDebit_eq_span_difference_of_short_alignment {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) (aligned : HalfSixShortOppositeStartsAligned rows fixed group) :
    halfSixGroupedRankPairDebit rows fixed group = halfSixGroupedSpanDifferenceDebit rows group L := by
  rw [halfSixGroupedSpanDifferenceDebit_eq_sum]
  unfold halfSixGroupedRankPairDebit
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro e on
  obtain ⟨different,forward,reverse⟩ := (mem_filter.mp on).2
  by_cases same : group e.1 = group e.2.1
  · rw [ite_eq_left same, ite_eq_left same]
    apply congrArg (L*·)
    have first := Nat.add_le_add_right forward.2.2.le (fixed e.1).val
    have second := Nat.add_le_add_right reverse.2.2.le (fixed e.2.1).val
    by_cases short :
        (rows e.1).idxOf e.2.2.2-(rows e.1).idxOf e.2.2.1 < L ∧
        (rows e.2.1).idxOf e.2.2.1-(rows e.2.1).idxOf e.2.2.2 < L
    · have starts := aligned e.1 e.2.1 e.2.2.1 e.2.2.2 ⟨same,different,forward,reverse⟩ short.1 short.2
      simpa only [Nat.add_sub_add_right] using
        commonPhaseCrossingOnlyCount_eq_span_difference_of_alignment positive first second starts
    · have saturated := not_and_or.mp short
      simp only [not_lt] at saturated
      have saturatedShifted :
          L ≤ (rows e.1).idxOf e.2.2.2+(fixed e.1).val-((rows e.1).idxOf e.2.2.1+(fixed e.1).val) ∨
          L ≤ (rows e.2.1).idxOf e.2.2.1+(fixed e.2.1).val-((rows e.2.1).idxOf e.2.2.2+(fixed e.2.1).val) := by
        simpa only [Nat.add_sub_add_right] using saturated
      simpa only [Nat.add_sub_add_right] using
        commonPhaseCrossingOnlyCount_eq_span_difference_of_saturation positive first second saturatedShifted
  · rw [ite_eq_right same, ite_eq_right same]

/-- The relative displacement for nesting the two short crossing
intervals, measured from the first comparison's starting rank. -/
def phaseShiftFitsSpanDifference (L a b c d : ℕ) : Prop :=
  let shift := (c%L+L-a%L)%L
  if b-a ≤ d-c then shift = 0 ∨ L+(b-a)-(d-c) ≤ shift else shift ≤ (b-a)-(d-c)

/-- For two nonempty proper comparison spans, the one-way charge is
minimal exactly when the shorter crossing interval fits inside the
longer one. The start of the longer interval can precede the start
of the shorter by at most the difference in their lengths. -/
theorem commonPhaseCrossingOnlyCount_eq_span_difference_iff {L a b c d : ℕ}
    (positive : 0 < L) (forward : a < b) (reverse : c < d)
    (shortForward : b-a < L) (shortReverse : d-c < L) :
    commonPhaseCrossingOnlyCount L a b c d = (b-a)-(d-c) ↔
      phaseShiftFitsSpanDifference L a b c d := by
  let shift := (c%L+L-a%L)%L
  have ltWidth : shift < L := Nat.mod_lt _ positive
  unfold commonPhaseCrossingOnlyCount phaseShiftFitsSpanDifference
  simp only [min_eq_right shortForward.le, min_eq_right shortReverse.le]
  change (L-(d-c)-shift-(L-(b-a))) +
      (min L (L+(L-(d-c))-shift) - max (L-(b-a)) (L-shift)) = (b-a)-(d-c) ↔ _
  split <;> omega

/-- Relative origins are permitted to differ when the shorter
crossing interval can fit inside the longer crossing interval. -/
def HalfSixShortOppositeStartsWithinSlack {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : Prop :=
  ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    let a := (rows i).idxOf x
    let b := (rows i).idxOf y
    let u := (rows j).idxOf y
    let v := (rows j).idxOf x
    b-a < L → v-u < L →
    phaseShiftFitsSpanDifference L (a+(fixed i).val) (b+(fixed i).val) (u+(fixed j).val) (v+(fixed j).val)

/-- The fixed-group rank-pair lower bound is attained exactly when
every short opposite pair satisfies its allowed cyclic displacement. -/
theorem halfSixGroupedRankPairDebit_eq_span_difference_iff_short_slack {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    halfSixGroupedRankPairDebit rows fixed group = halfSixGroupedSpanDifferenceDebit rows group L ↔
      HalfSixShortOppositeStartsWithinSlack rows fixed group := by
  let rank i x := (rows i).idxOf x
  let shiftedRank i x := rank i x+(fixed i).val
  let opposite := halfSixOppositePhaseCases rows
  let both := fun (e : Fin r × Fin r × Fin n × Fin n) =>
    min L (rank e.1 e.2.2.2-rank e.1 e.2.2.1) *
      (L-min L (rank e.2.1 e.2.2.1-rank e.2.1 e.2.2.2))
  let debit := fun (e : Fin r × Fin r × Fin n × Fin n) =>
    min L (rank e.1 e.2.2.2-rank e.1 e.2.2.1) - min L (rank e.2.1 e.2.2.1-rank e.2.1 e.2.2.2)
  let loss := fun (e : Fin r × Fin r × Fin n × Fin n) =>
    commonPhaseCrossingOnlyCount L (shiftedRank e.1 e.2.2.1) (shiftedRank e.1 e.2.2.2)
      (shiftedRank e.2.1 e.2.2.2) (shiftedRank e.2.1 e.2.2.1)
  let term := fun (amount : (Fin r × Fin r × Fin n × Fin n) → ℕ) e => if group e.1 = group e.2.1 then L*amount e else both e
  rw [halfSixGroupedSpanDifferenceDebit_eq_sum]
  unfold halfSixGroupedRankPairDebit
  dsimp only
  rw [Nat.add_left_cancel_iff]
  change (∑ e ∈ opposite, term loss e) = (∑ e ∈ opposite, term debit e) ↔ _
  have lower e (on : e ∈ opposite) : term debit e ≤ term loss e := by
    obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
    by_cases same : group e.1 = group e.2.1
    · simp only [term,ite_eq_left same]
      apply Nat.mul_le_mul_left
      have bound := span_difference_le_commonPhaseCrossingOnlyCount positive
        (Nat.add_le_add_right forward.2.2.le (fixed e.1).val)
        (Nat.add_le_add_right reverse.2.2.le (fixed e.2.1).val)
      simpa only [debit,loss,shiftedRank,rank,Nat.add_sub_add_right] using bound
    · simp only [term,ite_eq_right same,le_refl]
  have localCondition e (on : e ∈ opposite) (same : group e.1 = group e.2.1) :
      term debit e = term loss e ↔
        (rank e.1 e.2.2.2-rank e.1 e.2.2.1 < L →
          rank e.2.1 e.2.2.1-rank e.2.1 e.2.2.2 < L →
          phaseShiftFitsSpanDifference L (shiftedRank e.1 e.2.2.1) (shiftedRank e.1 e.2.2.2)
            (shiftedRank e.2.1 e.2.2.2) (shiftedRank e.2.1 e.2.2.1)) := by
    obtain ⟨_,forward,reverse⟩ := (mem_filter.mp on).2
    have first := Nat.add_lt_add_right forward.2.2 (fixed e.1).val
    have second := Nat.add_lt_add_right reverse.2.2 (fixed e.2.1).val
    rw [show term debit e = L*debit e by simp only [term,ite_eq_left same],
      show term loss e = L*loss e by simp only [term,ite_eq_left same],
      Nat.mul_right_inj (Nat.ne_of_gt positive),eq_comm]
    by_cases short :
        rank e.1 e.2.2.2-rank e.1 e.2.2.1 < L ∧ rank e.2.1 e.2.2.1-rank e.2.1 e.2.2.2 < L
    · have eq := commonPhaseCrossingOnlyCount_eq_span_difference_iff positive first second
        (by simpa only [Nat.add_sub_add_right] using short.1)
        (by simpa only [Nat.add_sub_add_right] using short.2)
      simpa only [debit,loss,shiftedRank,rank,short.1,short.2,true_implies,
        min_eq_right short.1.le,min_eq_right short.2.le,Nat.add_sub_add_right] using eq
    · have wide := not_and_or.mp short
      simp only [not_lt] at wide
      have saturation := commonPhaseCrossingOnlyCount_eq_span_difference_of_saturation
        positive first.le second.le (by simpa only [Nat.add_sub_add_right] using wide)
      refine iff_of_true (by simpa only [loss,debit,shiftedRank,rank,Nat.add_sub_add_right] using saturation) ?_
      intro h₁ h₂
      exact (short ⟨h₁,h₂⟩).elim
  rw [eq_comm,Finset.sum_eq_sum_iff_of_le lower]
  constructor
  · intro equal i j x y paired
    obtain ⟨same,different,forward,reverse⟩ := paired
    let e : Fin r × Fin r × Fin n × Fin n := ⟨i,j,x,y⟩
    have on : e ∈ opposite := mem_filter.mpr ⟨mem_univ _,different,forward,reverse⟩
    exact (localCondition e on same).mp (equal e on)
  · intro allowed e on
    by_cases same : group e.1 = group e.2.1
    · obtain ⟨different,forward,reverse⟩ := (mem_filter.mp on).2
      exact (localCondition e on same).mpr
        (allowed e.1 e.2.1 e.2.2.1 e.2.2.2 ⟨same,different,forward,reverse⟩)
    · simp only [term,ite_eq_right same]

private def groupOppositesAbsent {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (i : Fin r) (x : Fin n)
    (target : Fin c) (sourcePhase targetPhase : Fin L) : Prop :=
  ∀ j, j ≠ i → group j = target →
    phaseOppositeAbsent rows i x (shiftedGroupRowPhase (fixed i) sourcePhase)
      j (shiftedGroupRowPhase (fixed j) targetPhase)

private def groupOwnPhaseClear {n r c L : ℕ} (rows : Fin r → List (Fin n))
    (fixed : Fin r → Fin L) (group : Fin r → Fin c) (i : Fin r) (x : Fin n) (phase : Fin L) : Prop :=
  phaseCornerAbsent rows i x (shiftedGroupRowPhase (fixed i) phase) ∧
    groupOppositesAbsent rows fixed group i x (group i) phase phase

/-- After conditioning on the endpoint's group phase, each other
group supplies one factor for the absence of every reversal in that
group. Comparisons in a single group share their phase. -/
noncomputable def halfSixGroupedEndpointPhaseProbability {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) : ℚ :=
  1 - (∑ s : Fin L, if groupOwnPhaseClear rows fixed group i x s then
    ∏ h ∈ (univ : Finset (Fin c)).erase (group i),
      finitePhaseProbability (Fin L) (groupOppositesAbsent rows fixed group i x h s)
    else 0)/L

/-- The expected mask size sums exact mark probabilities for the
original incidences, retaining correlations within each group. -/
noncomputable def halfSixGroupedEndpointPhaseSum {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℚ :=
  ∑ cell ∈ pieceIncidences rows univ, halfSixGroupedEndpointPhaseProbability rows fixed group cell.1 cell.2

theorem halfSixGroupedPhaseMean_eq_endpoint_probabilities {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    halfSixGroupedPhaseMean rows fixed group = halfSixGroupedEndpointPhaseSum rows fixed group := by
  let T := Fin c → Fin L
  let event (cell : Fin r × Fin n) (offset : T) :=
    ∃ y, groupPhaseCrosses rows fixed cell.1 (offset (group cell.1)) cell.2 y ∧
      (ThreeBridgeCornerPairOn rows cell.1 cell.2 y ∨
        (Before rows cell.1 cell.2 y ∧ ∃ j, cell.1 ≠ j ∧ Before rows j y cell.2 ∧
          ¬ groupPhaseCrosses rows fixed j (offset (group j)) y cell.2))
  have expand :
      halfSixGroupedPhaseMean rows fixed group =
        𝔼 t : T, (((pieceIncidences rows univ).filter fun cell => event cell t).card : ℚ) := by
    unfold halfSixGroupedPhaseMean
    apply expect_congr rfl
    intro t _
    congr 1
  have endpointMean :
      (𝔼 t : T, (((pieceIncidences rows univ).filter fun cell => event cell t).card : ℚ)) =
        ∑ cell ∈ pieceIncidences rows univ, finitePhaseProbability T (event cell) := by
    convert expect_card_filter_eq_sum_probability (pieceIncidences rows univ) event using 2
    congr 1
    congr 1
    ext cell
    simp
  rw [expand,endpointMean]
  unfold halfSixGroupedEndpointPhaseSum
  have realization : Nonempty T := ⟨fun _ => ⟨0,positive⟩⟩
  apply sum_congr rfl
  intro cell _
  rcases cell with ⟨i,x⟩
  have absent : finitePhaseProbability T (fun t => ¬ event (i,x) t) =
      finitePhaseProbability T (fun t => groupOwnPhaseClear rows fixed group i x (t (group i)) ∧
        ∀ h, h ≠ group i → groupOppositesAbsent rows fixed group i x h (t (group i)) (t h)) := by
    apply finitePhaseProbability_congr
    intro t
    constructor
    · intro missing
      have opposite h (j : Fin r) (apart : j ≠ i) (atGroup : group j = h) :
          phaseOppositeAbsent rows i x (shiftedGroupRowPhase (fixed i) (t (group i)))
            j (shiftedGroupRowPhase (fixed j) (t h)) := by
        rintro ⟨y,cross,forward,reverse,live⟩
        exact missing ⟨y,cross,Or.inr ⟨forward,j,apart.symm,reverse,atGroup.symm ▸ live⟩⟩
      exact ⟨⟨fun ⟨y,cross,corner⟩ => missing ⟨y,cross,Or.inl corner⟩, opposite (group i)⟩,
        fun h _ => opposite h⟩
    · rintro ⟨⟨noCorner,noOwnOpposite⟩,noOtherOpposite⟩
        ⟨y,cross,corner | ⟨forward,j,apart,reverse,live⟩⟩
      · exact noCorner ⟨y,cross,corner⟩
      · by_cases together : group j = group i
        · exact noOwnOpposite j apart.symm together ⟨y,cross,forward,reverse,together ▸ live⟩
        · exact noOtherOpposite (group j) together j apart.symm rfl ⟨y,cross,forward,reverse,live⟩
  have conditioned := @finitePhaseProbability_condition_on_coordinate (Fin c)
    inferInstance inferInstance (fun _ => Fin L) (fun _ => inferInstance) (group i)
    (groupOwnPhaseClear rows fixed group i x) (fun s h => groupOppositesAbsent rows fixed group i x h s)
  rw [← @finitePhaseProbability_complement T inferInstance realization (event (i,x)), absent, conditioned]
  simp only [halfSixGroupedEndpointPhaseProbability,Fintype.card_fin]

/-- The longest protected comparison starting at this incidence. -/
noncomputable def halfSixCornerMaximumSpan {n r : ℕ}
    (rows : Fin r → List (Fin n)) (i : Fin r) (x : Fin n) : ℕ :=
  (univ.filter fun y => ThreeBridgeCornerPairOn rows i x y).sup
    (fun y => (rows i).idxOf y-(rows i).idxOf x)

/-- Protected comparisons with the same first endpoint cross in
nested phase sets, so their union is the crossing event at the
farthest protected endpoint. -/
theorem exists_group_corner_crosses_iff_maximum_span {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (i : Fin r) (x : Fin n) (s : Fin L) :
    (∃ y, groupPhaseCrosses rows fixed i s x y ∧ ThreeBridgeCornerPairOn rows i x y) ↔
     let start := (rows i).idxOf x + (shiftedGroupRowPhase (fixed i) s).val
     start/L ≠ (start+halfSixCornerMaximumSpan rows i x)/L := by
  let offset := (shiftedGroupRowPhase (fixed i) s).val
  let start := (rows i).idxOf x+offset
  let corners := univ.filter fun y => ThreeBridgeCornerPairOn rows i x y
  let span y := (rows i).idxOf y-(rows i).idxOf x
  change _ ↔ start/L ≠ (start+corners.sup span)/L
  constructor
  · rintro ⟨y,cross,corner⟩ equal
    have order : (rows i).idxOf x ≤ (rows i).idxOf y := corner.before.2.2.le
    have bound : span y ≤ corners.sup span := le_sup (mem_filter.mpr ⟨mem_univ _,corner⟩)
    have rank : (rows i).idxOf y+offset = start+span y := by dsimp [start,span]; omega
    have step : start ≤ start+span y := Nat.le_add_right _ _
    have upper : start+span y ≤ start+corners.sup span := Nat.add_le_add_left bound _
    change start/L ≠ ((rows i).idxOf y+offset)/L at cross
    rw [rank] at cross
    exact cross (Nat.le_antisymm (Nat.div_le_div_right step) (equal ▸ Nat.div_le_div_right upper))
  · intro cross
    have someCorner : corners.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro empty
      apply cross
      rw [empty,Finset.sup_empty]
      simp
    obtain ⟨y,on,maximal⟩ := Finset.exists_mem_eq_sup corners someCorner span
    have corner : ThreeBridgeCornerPairOn rows i x y := (mem_filter.mp on).2
    have order : (rows i).idxOf x ≤ (rows i).idxOf y := corner.before.2.2.le
    have rank : start+span y = (rows i).idxOf y+offset := by dsimp [start,span]; omega
    rw [maximal,rank] at cross
    exact ⟨y,cross,corner⟩

/-- The union of all protected cuts starting at a single incidence
marks exactly its largest clipped protected rank span of phases. -/
theorem card_group_corner_crosses_eq_maximum_span {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (i : Fin r) (x : Fin n) (positive : 0 < L) :
    (univ.filter fun s => ∃ y, groupPhaseCrosses rows fixed i s x y ∧
      ThreeBridgeCornerPairOn rows i x y).card = min L (halfSixCornerMaximumSpan rows i x) := by
  let a := (rows i).idxOf x
  let b := a+halfSixCornerMaximumSpan rows i x
  let origin := (fixed i).val
  have order : a ≤ b := Nat.le_add_right _ _
  have count := phasedComparison_crossing_count positive (Nat.add_le_add_right order origin)
  have span : b+origin-(a+origin) = halfSixCornerMaximumSpan rows i x := by
    simp only [b,Nat.add_sub_add_right,Nat.add_sub_cancel_left]
  rw [span] at count
  rw [← count]
  apply congrArg Finset.card
  ext s
  simp only [mem_filter,mem_univ,true_and]
  rw [exists_group_corner_crosses_iff_maximum_span rows fixed i x s]
  simpa only [a,b,origin,shiftedGroupRowPhase,Nat.add_comm s.val (fixed i).val,Nat.add_right_comm,
    Nat.add_assoc] using (comparison_crosses_at_rotated_rank (a := a) (b := b) positive (fixed i) s)

/-- The reverse predecessor closest to the target endpoint on a
specified target row, among comparisons already cut on the source. -/
noncomputable def halfSixClosestReversePredecessor {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L)
    (i : Fin r) (x : Fin n) (sourcePhase : Fin L) (j : Fin r) : Option ℕ :=
  let candidates := univ.filter fun y => groupPhaseCrosses rows fixed i sourcePhase x y ∧
    Before rows i x y ∧ Before rows j y x
  if found : candidates.Nonempty then
    some (candidates.sup' found fun y => (rows j).idxOf y)
  else none

/-- A reverse comparison can survive on a target row exactly when
the closest eligible reverse predecessor stays with its endpoint.
The eligibility of a predecessor uses the fixed source phase. -/
theorem group_phase_opposite_exists_iff_closest_reverse {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L)
    (i : Fin r) (x : Fin n) (s : Fin L) (j : Fin r) (t : Fin L) :
    (∃ y, groupPhaseCrosses rows fixed i s x y ∧ Before rows i x y ∧ Before rows j y x ∧
      ¬ groupPhaseCrosses rows fixed j t y x) ↔
    ∃ rank, halfSixClosestReversePredecessor rows fixed i x s j = some rank ∧
      (rank+(shiftedGroupRowPhase (fixed j) t).val)/L =
        ((rows j).idxOf x+(shiftedGroupRowPhase (fixed j) t).val)/L := by
  let candidates := univ.filter fun y => groupPhaseCrosses rows fixed i s x y ∧
    Before rows i x y ∧ Before rows j y x
  let offset := (shiftedGroupRowPhase (fixed j) t).val
  let atRank y := (rows j).idxOf y
  have eligible {y} : y ∈ candidates ↔
      groupPhaseCrosses rows fixed i s x y ∧ Before rows i x y ∧ Before rows j y x := by
    simp [candidates]
  by_cases found : candidates.Nonempty
  · obtain ⟨closest,on,maximal⟩ := Finset.exists_mem_eq_sup' found atRank
    have antecedent := eligible.mp on
    have last : atRank closest ≤ (rows j).idxOf x := antecedent.2.2.2.2.le
    have selection : halfSixClosestReversePredecessor rows fixed i x s j = some (atRank closest) := by
      unfold halfSixClosestReversePredecessor
      rw [dite_eq_left found,maximal]
    rw [selection]
    constructor
    · rintro ⟨y,cross,forward,reverse,live⟩
      have bound : atRank y ≤ atRank closest :=
        (Finset.le_sup' atRank (eligible.mpr ⟨cross,forward,reverse⟩)).trans_eq maximal
      have low : (atRank y+offset)/L ≤ (atRank closest+offset)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right bound offset)
      have high : (atRank closest+offset)/L ≤ ((rows j).idxOf x+offset)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right last offset)
      have same : (atRank y+offset)/L = ((rows j).idxOf x+offset)/L := not_ne_iff.mp live
      exact ⟨atRank closest,rfl,Nat.le_antisymm high (same ▸ low)⟩
    · rintro ⟨rank,eq,same⟩
      have rank_eq := Option.some.inj eq
      rw [← rank_eq] at same
      exact ⟨closest,antecedent.1,antecedent.2.1,antecedent.2.2,not_ne_iff.mpr same⟩
  · have none : halfSixClosestReversePredecessor rows fixed i x s j = none := by
      unfold halfSixClosestReversePredecessor
      rw [dite_eq_right found]
    rw [none]
    constructor
    · rintro ⟨y,cross,forward,reverse,_⟩
      exact (found ⟨y,eligible.mpr ⟨cross,forward,reverse⟩⟩).elim
    · rintro ⟨_,eq,_⟩
      cases eq


theorem halfSixClosestReversePredecessor_lt {n r L : ℕ}
    {rows : Fin r → List (Fin n)} {fixed : Fin r → Fin L}
    {i : Fin r} {x : Fin n} {s : Fin L} {j : Fin r} {rank : ℕ}
    (selected : halfSixClosestReversePredecessor rows fixed i x s j = some rank) :
    rank < (rows j).idxOf x := by
  unfold halfSixClosestReversePredecessor at selected
  dsimp only at selected
  split at selected
  · rename_i found
    have eq := Option.some.inj selected
    obtain ⟨y, on, maximal⟩ := Finset.exists_mem_eq_sup' found (fun y => (rows j).idxOf y)
    rw [← eq, maximal]
    exact (mem_filter.mp on).2.2.2.2.2
  · contradiction

/-- Phases where the endpoints of an ordered comparison stay in one
block. The two intervals split at the wrap of the start residue. -/
def comparisonSurvivalPhaseResidues (L a b : ℕ) : Finset ℕ :=
  let start := a % L
  let limit := L - min L (b - a)
  Ico 0 (limit - start) ∪ Ico (L - start) (min L (L - start + limit))

theorem comparisonSurvivalPhaseResidues_lt {L a b u : ℕ}
    (on : u ∈ comparisonSurvivalPhaseResidues L a b) : u < L := by
  simp only [comparisonSurvivalPhaseResidues, mem_union, mem_Ico, lt_min_iff] at on
  have limit : L - min L (b - a) ≤ L := Nat.sub_le _ _
  omega

theorem mem_comparisonSurvivalPhaseResidues_iff {L a b : ℕ} (positive : 0 < L)
    (ordered : a ≤ b) (s : Fin L) :
    s.val ∈ comparisonSurvivalPhaseResidues L a b ↔ (a + s.val)/L = (b + s.val)/L := by
  let start := a % L
  let limit := L - min L (b - a)
  have startLt : start < L := Nat.mod_lt _ positive
  have limitLe : limit ≤ L := Nat.sub_le _ _
  have threshold := (phasedComparison_crosses_iff_mem_residues positive ordered s).not
  rw [not_ne_iff, mem_Ico, not_and_or] at threshold
  have rankLt := Nat.mod_lt (a + s.val) positive
  have reduction : (a + s.val) % L = (start + s.val) % L :=
    (Nat.mod_add_mod a L s.val).symm
  rw [reduction] at threshold
  rw [threshold]
  change s.val ∈ Ico 0 (limit - start) ∪ Ico (L - start) (min L (L - start + limit)) ↔ _
  simp only [mem_union, mem_Ico, lt_min_iff, Nat.zero_le, true_and]
  have residueLt := Nat.mod_lt (start + s.val) positive
  have phaseLt := s.isLt
  by_cases wraps : L ≤ start + s.val
  · rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (show start + s.val - L < L by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge wraps)]
    omega

/-- Union the target phases that keep an eligible reverse comparison
in one block, using one closest predecessor per target row. -/
noncomputable def halfSixGroupReverseSurvivalPhases {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (target : Fin c) (sourcePhase : Fin L) : Finset ℕ :=
  (univ.filter fun j => j ≠ i ∧ group j = target).biUnion fun j =>
    match halfSixClosestReversePredecessor rows fixed i x sourcePhase j with
    | none => ∅
    | some rank =>
      comparisonSurvivalPhaseResidues L (rank + (fixed j).val) ((rows j).idxOf x + (fixed j).val)

theorem halfSixGroupReverseSurvivalPhases_lt {n r c L : ℕ}
    {rows : Fin r → List (Fin n)} {fixed : Fin r → Fin L} {group : Fin r → Fin c}
    {i : Fin r} {x : Fin n} {target : Fin c} {sourcePhase : Fin L} {u : ℕ}
    (on : u ∈ halfSixGroupReverseSurvivalPhases rows fixed group i x target sourcePhase) : u < L := by
  obtain ⟨j, _, hit⟩ := mem_biUnion.mp on
  split at hit
  · exact ((notMem_empty u) hit).elim
  · exact comparisonSurvivalPhaseResidues_lt hit

private theorem groupOppositesAbsent_iff_notMem_survivalPhases {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s t : Fin L) (positive : 0 < L) :
    groupOppositesAbsent rows fixed group i x h s t ↔
      t.val ∉ halfSixGroupReverseSurvivalPhases rows fixed group i x h s := by
  constructor
  · intro absent on
    obtain ⟨j, selected, live⟩ := mem_biUnion.mp on
    obtain ⟨apart, atGroup⟩ := (mem_filter.mp selected).2
    cases eq : halfSixClosestReversePredecessor rows fixed i x s j with
    | none =>
      simp only [eq, notMem_empty] at live
    | some rank =>
      rw [eq] at live
      have order := (halfSixClosestReversePredecessor_lt eq).le
      have same := (mem_comparisonSurvivalPhaseResidues_iff positive
        (Nat.add_le_add_right order (fixed j).val) t).mp live
      have rotated := (comparison_crosses_at_rotated_rank (a := rank)
        (b := (rows j).idxOf x) positive (fixed j) t).not
      simp only [not_ne_iff, Nat.add_comm t.val (fixed j).val] at rotated
      have witness := (group_phase_opposite_exists_iff_closest_reverse rows fixed i x s j t).mpr
        ⟨rank, eq, rotated.mpr same⟩
      exact absent j apart atGroup witness
  · intro absent j apart atGroup active
    obtain ⟨rank, eq, live⟩ :=
      (group_phase_opposite_exists_iff_closest_reverse rows fixed i x s j t).mp active
    have order := (halfSixClosestReversePredecessor_lt eq).le
    have rotated := (comparison_crosses_at_rotated_rank (a := rank)
      (b := (rows j).idxOf x) positive (fixed j) t).not
    simp only [not_ne_iff, Nat.add_comm t.val (fixed j).val] at rotated
    have inInterval := (mem_comparisonSurvivalPhaseResidues_iff positive
      (Nat.add_le_add_right order (fixed j).val) t).mpr (rotated.mp live)
    apply absent
    apply mem_biUnion.mpr
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, apart, atGroup⟩, by rw [eq]; exact inInterval⟩

private theorem probability_groupOppositesAbsent_eq_card {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s : Fin L) (positive : 0 < L) :
    finitePhaseProbability (Fin L) (groupOppositesAbsent rows fixed group i x h s) =
      ((L - (halfSixGroupReverseSurvivalPhases rows fixed group i x h s).card : ℕ) : ℚ)/L := by
  let phases := halfSixGroupReverseSurvivalPhases rows fixed group i x h s
  have count := card_common_phases_with_residue_in 0 positive phases
    (fun _ on => halfSixGroupReverseSurvivalPhases_lt on)
  have same : (univ.filter fun t : Fin L => (0 + t.val)%L ∈ phases) =
      univ.filter fun t : Fin L => t.val ∈ phases := by
    ext t
    simp [Nat.mod_eq_of_lt t.isLt]
  rw [same] at count
  have complement : (univ.filter (groupOppositesAbsent rows fixed group i x h s)) =
      (univ : Finset (Fin L)) \ univ.filter (fun t : Fin L => t.val ∈ phases) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    exact groupOppositesAbsent_iff_notMem_survivalPhases rows fixed group i x h s t positive
  unfold finitePhaseProbability
  rw [complement, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, count]

/-- The exact grouped mark probability using a maximum corner span
and one interval union for each target group and source phase. -/
noncomputable def halfSixGroupedRankEndpointProbability {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) : ℚ :=
  1 - (∑ s : Fin L,
    let start := (rows i).idxOf x + (shiftedGroupRowPhase (fixed i) s).val
    if start/L = (start + halfSixCornerMaximumSpan rows i x)/L ∧
        s.val ∉ halfSixGroupReverseSurvivalPhases rows fixed group i x (group i) s then
      ∏ h ∈ (univ : Finset (Fin c)).erase (group i),
        ((L - (halfSixGroupReverseSurvivalPhases rows fixed group i x h s).card : ℕ) : ℚ)/L
    else 0)/L

theorem halfSixGroupedEndpointPhaseProbability_eq_rank_probability {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (positive : 0 < L) :
    halfSixGroupedEndpointPhaseProbability rows fixed group i x =
      halfSixGroupedRankEndpointProbability rows fixed group i x := by
  unfold halfSixGroupedEndpointPhaseProbability halfSixGroupedRankEndpointProbability
  congr 2
  apply sum_congr rfl
  intro s _
  have own : groupOwnPhaseClear rows fixed group i x s ↔
      let start := (rows i).idxOf x + (shiftedGroupRowPhase (fixed i) s).val
      start/L = (start + halfSixCornerMaximumSpan rows i x)/L ∧
        s.val ∉ halfSixGroupReverseSurvivalPhases rows fixed group i x (group i) s := by
    unfold groupOwnPhaseClear phaseCornerAbsent
    exact and_congr
      ((exists_group_corner_crosses_iff_maximum_span rows fixed i x s).not.trans not_ne_iff)
      (groupOppositesAbsent_iff_notMem_survivalPhases rows fixed group i x (group i) s s positive)
  rw [if_congr own]
  · exact prod_congr rfl fun h _ =>
      probability_groupOppositesAbsent_eq_card rows fixed group i x h s positive
  · rfl


/-- The exact grouped mean, with each conditional event evaluated by
its comparison ranks and target interval unions. -/
noncomputable def halfSixGroupedRankEndpointSum {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℚ :=
  ∑ cell ∈ pieceIncidences rows univ, halfSixGroupedRankEndpointProbability rows fixed group cell.1 cell.2

theorem halfSixGroupedPhaseMean_eq_rank_endpoint_sum {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    halfSixGroupedPhaseMean rows fixed group = halfSixGroupedRankEndpointSum rows fixed group := by
  rw [halfSixGroupedPhaseMean_eq_endpoint_probabilities rows fixed group positive]
  exact sum_congr rfl fun cell _ =>
    halfSixGroupedEndpointPhaseProbability_eq_rank_probability rows fixed group cell.1 cell.2 positive


/-- A unique eligible predecessor determines the selected target
rank, with eligibility written in terms of the source offset. -/
theorem halfSixClosestReversePredecessor_eq_some_of_unique_candidate {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L)
    (i j : Fin r) (x y : Fin n) (s : Fin L)
    (only : ∀ z,
      let offset := ((fixed i).val+s.val)%L
      (((rows i).idxOf x+offset)/L ≠ ((rows i).idxOf z+offset)/L ∧
        Before rows i x z ∧ Before rows j z x) ↔ z = y) :
    halfSixClosestReversePredecessor rows fixed i x s j = some ((rows j).idxOf y) := by
  let candidates := univ.filter fun z => groupPhaseCrosses rows fixed i s x z ∧
    Before rows i x z ∧ Before rows j z x
  have singleton : candidates = {y} := by
    ext z
    simp only [candidates, mem_filter, mem_univ, true_and, mem_singleton]
    exact only z
  change (if h : candidates.Nonempty then some (candidates.sup' h fun z => (rows j).idxOf z) else none) = _
  simp [singleton]

end OnlineReachabilityPreservers
