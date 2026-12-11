import OnlineReachabilityPreservers.MarkedComponentCleaning
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming

/-! Pack marked components in the quarter-sized rectangle from the
output-average cleaning argument. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- At the output-average rectangle width, all components fitting within
a quarter-width suffices for the budget and bounds the peeling charge. -/
theorem quarterComponentBinBudget {q m : ℕ} (positive : 0 < q) :
    let W := 2*m/q
    let C := W-W/4+1
    q/4 + m/C ≤ q ∧ 6*W*(q/4 + m/C) ≤ 11*m := by
  let W := 2*m/q
  let C := W-W/4+1
  have Cpos : 0 < C := by dsimp only [C]; omega
  have cap : 3*(W+1) ≤ 4*C := by dsimp only [C]; omega
  have next : 2*m < (W+1)*q := Nat.lt_mul_of_div_lt (show 2*m/q < W+1 by omega) positive
  have massBound : 6*m ≤ 4*(C*q) := calc
    _ = 3*(2*m) := by ring
    _ ≤ 3*((W+1)*q) := Nat.mul_le_mul_left 3 next.le
    _ = (3*(W+1))*q := by ring
    _ ≤ (4*C)*q := Nat.mul_le_mul_right q cap
    _ = _ := by ring
  have binMass := Nat.div_mul_le_self m C
  have copies : 3*(m/C) ≤ 2*q := by
    apply Nat.le_of_mul_le_mul_right (c := 2*C) _ (by omega)
    calc
      _ = 6*((m/C)*C) := by ring
      _ ≤ 6*m := Nat.mul_le_mul_left 6 binMass
      _ ≤ 4*(C*q) := massBound
      _ = _ := by ring
  have quarter : 4*(q/4) ≤ q := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self q 4
  have room : q/4 + m/C ≤ q := by omega
  have halfCharge : 4*W*(q/4) ≤ 2*m := calc
    _ = (4*(q/4))*W := by ring
    _ ≤ q*W := Nat.mul_le_mul_right W quarter
    _ = W*q := Nat.mul_comm _ _
    _ ≤ _ := Nat.div_mul_le_self (2*m) q
  have otherCharge : 3*W*(m/C) ≤ 4*m := calc
    _ = (3*W)*(m/C) := rfl
    _ ≤ (4*C)*(m/C) := Nat.mul_le_mul_right (m/C) (by omega)
    _ = 4*((m/C)*C) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 binMass
  refine ⟨room,?_⟩
  calc
    _ = 6*(W*(q/4)) + 6*(W*(m/C)) := by ring
    _ ≤ 11*m := by
      have base : 4*(W*(q/4)) ≤ 2*m := by simpa only [Nat.mul_assoc] using halfCharge
      have extra : 3*(W*(m/C)) ≤ 4*m := by simpa only [Nat.mul_assoc] using otherCharge
      omega

/-- Peeling from a supported rectangle charges integer incidence counts
for each vertex or row removed. -/
theorem regularization_list_output_average_rounded_peel_charge_after_caps_on_support {W J : Type*}
    [LinearOrder W] [Fintype W] [LinearOrder J] [Fintype J] {half : Bool}
    {k n p D L : ℕ} (after : J → List W)
    (afterSimple : ∀ i, (after i).Nodup) (legalAfter : localOrderAdmissible half k after)
    (vertices : Finset W) (rows : Finset J)
    (vSize : vertices.card ≤ n) (iSize : rows.card ≤ p)
    (vertexSupport : ∀ i v, v ∈ after i → v ∈ vertices)
    (rowSupport : ∀ i, after i ≠ [] → i ∈ rows)
    (length : ∀ i, (after i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (after i).toFinset) v).card ≤ D) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (after i).length) ≤ (∑ i, (clean i).length) +
        ((D-1)/4 * vertices.card + (L-1)/4 * rows.card) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (after i).length) ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (after i).length
  let Z (i : J) := (after i).toFinset
  have total : (∑ i, (Z i).card) = M :=
    sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (afterSimple i))
  have supported (i : J) : Z i ⊆ vertices := fun _ h =>
    vertexSupport i _ (List.mem_toFinset.mp h)
  have inputMass : (∑ i : rows, (rectanglePaths Z vertices rows i).card) = M := by
    calc
      _ = ∑ i : rows, (Z i.val).card := by
        apply sum_congr rfl
        intro i _
        apply Finset.card_bij (fun v _ => v.val)
        · intro v on
          exact (mem_filter.mp on).2
        · intro v _ w _ eq
          exact Subtype.ext eq
        · intro v on
          exact ⟨⟨v,supported i.val on⟩,mem_filter.mpr ⟨mem_attach _ _,on⟩,rfl⟩
      _ = ∑ i ∈ rows, (Z i).card := (sum_subtype rows (fun _ => Iff.rfl) (fun i => (Z i).card)).symm
      _ = ∑ i, (Z i).card := sum_subset (subset_univ rows) (by
        intro i _ outside
        have empty : after i = [] := by
          by_contra live
          exact outside (rowSupport i live)
        simp [Z,empty])
      _ = M := total
  obtain ⟨A,aSub,B,bSub,keep,minDegree,minLength⟩ :=
    rectanglePaths_prune_integer Z vertices rows ((D-1)/4) ((L-1)/4)
  have geQuarter {width weight : ℕ} (above : (width-1)/4 < weight) :
      (width:ℝ)/4 ≤ weight := by
    have product : width-1 < weight*4 := (Nat.div_lt_iff_lt_mul (by omega)).mp above
    have justified : width ≤ weight*4 := by omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by exact_mod_cast justified)
  rw [inputMass] at keep
  let restricted := restrictListPaths after A B
  have restrictedSimple (i : B) : (restricted i).Nodup := restrictListPath_nodup (afterSimple i.val) A
  have marks : (fun i => (restricted i).toFinset) = rectanglePaths Z A B :=
    funext (restrictListPaths_toFinset after A B)
  have mass : (∑ i : B, (restricted i).length) = ∑ i : B, (rectanglePaths Z A B i).card :=
    sum_congr rfl (fun i _ =>
      (List.toFinset_card_of_nodup (restrictedSimple i)).symm.trans (congrArg Finset.card (congrFun marks i)))
  have rowLength (i : B) : (restricted i).length = (rectanglePaths Z A B i).card :=
    (List.toFinset_card_of_nodup (restrictedSimple i)).symm.trans (congrArg Finset.card (congrFun marks i))
  have cap : listOutputAverageCaps restricted := by
    apply listOutputAverageCaps_of_widths restricted restrictedSimple D L
    · intro v
      rw [marks]
      exact ⟨geQuarter (minDegree v), Nat.cast_le.mpr ((rectanglePaths_degree_le Z A B v).trans (degree v.val))⟩
    · intro i
      have bound : (restricted i).length ≤ L := by
        rw [show (restricted i).length = ((after i.val).toFinset ∩ A).card from
          restrictListPath_length (afterSimple i.val) A]
        exact (card_le_card inter_subset_left).trans ((List.toFinset_card_le _).trans (length i.val))
      exact ⟨by rw [rowLength]; exact geQuarter (minLength i), Nat.cast_le.mpr bound⟩
  have legal : localOrderAdmissible half k restricted := by
    cases half
    · exact restrictListPaths_fullFree afterSimple legalAfter A B
    · exact restrictListPaths_halfFree afterSimple legalAfter A B
  obtain ⟨clean,cleanSimple,cleanLegal,cleanMass,cleanCaps⟩ :=
    listOutputAverageCaps_relabel restricted restrictedSimple half legal cap
  refine ⟨Fintype.card A, ?_, Fintype.card B, ?_, clean, cleanSimple, cleanLegal, ?_, ?_, cleanCaps⟩
  · simpa only [Fintype.card_coe] using (card_le_card aSub).trans vSize
  · simpa only [Fintype.card_coe] using (card_le_card bSub).trans iSize
  · rw [cleanMass, mass]
    exact keep.trans_eq (Nat.add_assoc _ _ _)
  · rw [cleanMass, mass]
    exact (rectanglePaths_mass_le Z A B).trans_eq total

/-- Peeling from a rectangle containing every incidence charges only
its supplied rows and vertices. -/
theorem regularization_list_output_average_peel_charge_after_caps_on_support {W J : Type*}
    [LinearOrder W] [Fintype W] [LinearOrder J] [Fintype J] {half : Bool}
    {k n p D L : ℕ} (after : J → List W)
    (afterSimple : ∀ i, (after i).Nodup) (legalAfter : localOrderAdmissible half k after)
    (vertices : Finset W) (rows : Finset J)
    (vSize : vertices.card ≤ n) (iSize : rows.card ≤ p)
    (vertexSupport : ∀ i v, v ∈ after i → v ∈ vertices)
    (rowSupport : ∀ i, after i ≠ [] → i ∈ rows)
    (length : ∀ i, (after i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (after i).toFinset) v).card ≤ D) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      ((∑ i, (after i).length : ℕ) : ℝ) ≤ (∑ i, (clean i).length : ℕ) +
        ((D : ℝ)/4 * vertices.card + (L : ℝ)/4 * rows.card) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (after i).length) ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,valid,legal,kept,within,caps⟩ :=
    regularization_list_output_average_rounded_peel_charge_after_caps_on_support
      after afterSimple legalAfter vertices rows vSize iSize vertexSupport rowSupport length degree
  have roundedFee (width : ℕ) : (((width-1)/4 : ℕ) : ℝ) ≤ (width:ℝ)/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    exact_mod_cast (Nat.div_mul_le_self (width-1) 4).trans (Nat.sub_le width 1)
  have keepReal : ((∑ i, (after i).length : ℕ):ℝ) ≤
      (∑ i, (clean i).length : ℕ) +
        ((((D-1)/4 : ℕ):ℝ)*vertices.card + (((L-1)/4 : ℕ):ℝ)*rows.card) := by
    exact_mod_cast kept
  have fees := add_le_add
    (mul_le_mul_of_nonneg_right (roundedFee D) (by positivity : (0:ℝ) ≤ vertices.card))
    (mul_le_mul_of_nonneg_right (roundedFee L) (by positivity : (0:ℝ) ≤ rows.card))
  exact ⟨v,vf,q,qf,clean,valid,legal,keepReal.trans (add_le_add le_rfl fees),within,caps⟩

/-- Peeling after width-capping loses at most the two charges determined
by the widths and copied alphabet sizes. -/
theorem regularization_list_output_average_peel_charge_after_caps {W J : Type*}
    [LinearOrder W] [Fintype W] [LinearOrder J] [Fintype J] {half : Bool}
    {k n p D L : ℕ} (after : J → List W)
    (afterSimple : ∀ i, (after i).Nodup) (legalAfter : localOrderAdmissible half k after)
    (vSize : Fintype.card W ≤ n) (iSize : Fintype.card J ≤ p)
    (length : ∀ i, (after i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (after i).toFinset) v).card ≤ D) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      ((∑ i, (after i).length : ℕ) : ℝ) ≤ (∑ i, (clean i).length : ℕ) +
        ((D : ℝ)/4 * Fintype.card W + (L : ℝ)/4 * Fintype.card J) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (after i).length) ∧ listOutputAverageCaps clean := by
  simpa only [card_univ] using
    regularization_list_output_average_peel_charge_after_caps_on_support after afterSimple legalAfter
      univ univ (by simpa only [card_univ] using vSize) (by simpa only [card_univ] using iSize)
      (fun _ _ _ => mem_univ _) (fun _ _ => mem_univ _) length degree

/-- Peel after width-capping when the total charge allows the
desired retention factor at the witness's own averages. -/
theorem regularization_list_output_average_peel_after_caps {W J : Type*}
    [LinearOrder W] [Fintype W] [LinearOrder J] [Fintype J] {half : Bool}
    {k n p D L retention : ℕ} (after : J → List W)
    (afterSimple : ∀ i, (after i).Nodup) (legalAfter : localOrderAdmissible half k after)
    (vSize : Fintype.card W ≤ n) (iSize : Fintype.card J ≤ p)
    (length : ∀ i, (after i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (after i).toFinset) v).card ≤ D)
    (loss : (retention : ℝ)*((D : ℝ)/4 * Fintype.card W + (L : ℝ)/4 * Fintype.card J) +
      (∑ i, (after i).length : ℕ) ≤ (retention : ℝ)*(∑ i, (after i).length : ℕ)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (after i).length) ≤ retention*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (after i).length) ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, simple, legal, keep, bound, caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps after afterSimple legalAfter
      vSize iSize length degree
  refine ⟨v, vFit, q, qFit, clean, simple, legal, ?_, bound, caps⟩
  have scaled := mul_le_mul_of_nonneg_left keep (show (0 : ℝ) ≤ retention by positivity)
  exact_mod_cast (show ((∑ i, (after i).length : ℕ) : ℝ) ≤
    (retention : ℝ)*((∑ i, (clean i).length : ℕ) : ℝ) by
    linarith only [scaled, loss])

/-- Peel below one quarter of each splitting width and retain at
least one twelfth of the mass when the copy counts satisfy the charge bounds. -/
theorem regularization_list_output_average_peel_component_packing {W J : Type*}
    [LinearOrder W] [Fintype W] [LinearOrder J] [Fintype J] {half : Bool}
    {k n p D L : ℕ} (after : J → List W)
    (afterSimple : ∀ i, (after i).Nodup) (legalAfter : localOrderAdmissible half k after)
    (vSize : Fintype.card W ≤ n) (iSize : Fintype.card J ≤ p)
    (length : ∀ i, (after i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (after i).toFinset) v).card ≤ D)
    (lossV : 6*D*Fintype.card W ≤ 11*(∑ i, (after i).length))
    (lossI : 6*L*Fintype.card J ≤ 11*(∑ i, (after i).length)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      (∑ i, (after i).length) ≤ 12*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (after i).length) ∧ listOutputAverageCaps clean := by
  have v : 6*(D : ℝ)*Fintype.card W ≤ 11*((∑ i, (after i).length : ℕ) : ℝ) := by
    exact_mod_cast lossV
  have r : 6*(L : ℝ)*Fintype.card J ≤ 11*((∑ i, (after i).length : ℕ) : ℝ) := by
    exact_mod_cast lossI
  exact regularization_list_output_average_peel_after_caps (retention := 12)
    after afterSimple legalAfter vSize iSize length degree (by linarith only [v, r])

/-- Every vertex fits in one bin or has small marked components. -/
def markedDegreeRoomAt {a b : ℕ} (paths : Fin b → List (Fin a)) (k D : ℕ) : Prop :=
  ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D ∨
    ∀ c, (packingComponentVertices (markedDegreeGroupGraph paths k v) c).card ≤ D/4

/-- Every row fits in one bin or has small marked components. -/
def markedRowRoomAt {I V : Type*} [DecidableEq V] (paths : I → List V) (k L : ℕ) : Prop :=
  ∀ i, (paths i).toFinset.card ≤ L ∨
    ∀ c, (packingComponentVertices (markedRowGroupGraph paths k i) c).card ≤ L/4

/-- Test each axis at its own width. -/
def markedComponentRoomAt {a b : ℕ} (paths : Fin b → List (Fin a)) (k D L : ℕ) : Prop :=
  markedDegreeRoomAt paths k D ∧ markedRowRoomAt paths k L

/-- Test both axes at the splitting widths of the chosen rectangle. -/
def markedComponentQuarterRoom {a b : ℕ} (paths : Fin b → List (Fin a)) (k n p : ℕ) : Prop :=
  let m := ∑ i, (paths i).length
  markedComponentRoomAt paths k (2*m/n) (2*m/p)

/-- Pack marked components at the actual widths of a quarter-sized
rectangle and clean at the witness's own averages. -/
theorem regularization_list_output_average_quarter_marked_components {n p a b k : ℕ} {half : Bool}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (room : markedComponentQuarterRoom paths k n p) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 12*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let D := 2*M/n
  let L := 2*M/p
  let copied := markedComponentCopiedPaths paths k D
  let pieces := markedComponentPackedRows copied k L
  have lengths (i : Fin b) : (copied i).length = (paths i).length := by
    simpa only [List.length_map] using congrArg List.length (markedComponentCopiedPaths_project paths k D i)
  have copiedMass : (∑ i, (copied i).length) = M := sum_congr rfl (fun i _ => lengths i)
  have copiedSimple (i : Fin b) : (copied i).Nodup :=
    List.Nodup.of_map (fun v => v.fst) ((markedComponentCopiedPaths_project paths k D i).symm ▸ simple i)
  have copiedRoom := markedComponentCopiedPaths_row_room (D := D) simple room.2
  have pieceSimple (i) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist copied k L i).nodup (copiedSimple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) copiedSimple
    (markedComponentCopiedPaths_admissible (D := D) simple allowed)
  have pieceLength : ∀ i, (pieces i).length ≤ L :=
    markedComponentPackedRows_length_of_local_room copiedSimple (Nat.div_le_self L 4) copiedRoom
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ D :=
    (markedComponentPackedRows_degree copied k L v).trans
      (markedComponentCopiedPaths_degree_of_local_room (Nat.div_le_self D 4) room.1 v)
  have pieceMass : (∑ i, (pieces i).length) = M :=
    (markedComponentPackedRows_mass copied copiedSimple k L).trans copiedMass
  have vCount := (markedComponentCopiedPaths_count_of_local_room simple
    (Nat.div_le_self D 4) room.1).trans (Nat.add_le_add_right vertices _)
  have iCount : Fintype.card (MarkedComponentRow copied k L) ≤ p/4 + M/(L-L/4+1) := by
    have bound := (markedComponentPackedRows_count_of_local_room copiedSimple
      (Nat.div_le_self L 4) copiedRoom).trans (Nat.add_le_add_right indices _)
    rwa [copiedMass] at bound
  obtain ⟨budgetV, lossV⟩ := quarterComponentBinBudget (m := M) hn
  obtain ⟨budgetI, lossI⟩ := quarterComponentBinBudget (m := M) hp
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retained, bounded, caps⟩ :=
    regularization_list_output_average_peel_component_packing pieces pieceSimple pieceFree
      (vCount.trans budgetV) (iCount.trans budgetI) pieceLength pieceDegree
      (pieceMass.symm ▸ (Nat.mul_le_mul_left (6*D) vCount).trans lossV)
      (pieceMass.symm ▸ (Nat.mul_le_mul_left (6*L) iCount).trans lossI)
  rw [pieceMass] at retained bounded
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retained, bounded, caps⟩

/-- All quarter-sized rectangles with enough retained mass admit the
local component packing, after relabeling the rectangle to finite ordinals. -/
def markedComponentRectanglesRoom {n p : ℕ} (paths : Fin p → List (Fin n)) (k : ℕ) : Prop :=
  ∀ (A : Finset (Fin n)) (B : Finset (Fin p)),
    A.card ≤ n/4 → B.card ≤ p/4 →
    (∑ i, (paths i).length) ≤ 49*(∑ i : B, (restrictListPaths paths A B i).length) →
    markedComponentQuarterRoom (relabelListPathsFin (restrictListPaths paths A B)) k n p

/-- Relabel a chosen supported rectangle and apply its packing and
peeling guarantee at the actual rectangle widths. -/
theorem regularization_list_output_average_of_marked_component_rectangle
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (A : Finset (Fin n)) (B : Finset (Fin p))
    (aFit : A.card ≤ n/4) (bFit : B.card ≤ p/4)
    (room : markedComponentQuarterRoom (relabelListPathsFin (restrictListPaths paths A B)) k n p) :
    let m := ∑ i : B, (restrictListPaths paths A B i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      m ≤ 12*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let quarter := restrictListPaths paths A B
  let m := ∑ i : B, (quarter i).length
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have quarterAllowed : localOrderAdmissible half k quarter := by
    cases half
    · exact restrictListPaths_fullFree simple allowed A B
    · exact restrictListPaths_halfFree simple allowed A B
  obtain ⟨ordSimple, ordAllowed, ordMass, _, _⟩ :=
    relabelListPathsFin_spec quarter quarterSimple quarterAllowed
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
    regularization_list_output_average_quarter_marked_components _ ordSimple ordAllowed hn hp
      (by simpa only [Fintype.card_coe] using aFit)
      (by simpa only [Fintype.card_coe] using bFit)
      room
  rw [ordMass] at keep bound
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩

/-- Check the component room on mass-retaining quarter rectangles of a
supplied family with at least half the original mass. -/
theorem regularization_list_output_average_of_retained_quarter_marked_components
    {n p k M : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length) ≤ M)
    (room : 392*max n p < M → markedComponentRectanglesRoom paths k) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 1176*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
      regularization_list_output_average_of_linear_mass (k := k) half hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega, bound, caps⟩
  let K := ∑ i, (paths i).length
  have count (i : Fin p) : (paths i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    simpa only [Fintype.card_fin] using card_le_univ (paths i).toFinset
  have total : K ≤ p*n := (sum_le_sum (fun i _ => count i)).trans_eq (by simp)
  have doubled : M ≤ 2*(p*n) := retained.trans (Nat.mul_le_mul_left _ total)
  have vMax := le_max_left n p
  have iMax := le_max_right n p
  have vEnough : 4 ≤ n := by
    by_contra! few
    have bound := doubled.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p (show n ≤ 4 by omega)))
    omega
  have iEnough : 4 ≤ p := by
    by_contra! few
    have bound := doubled.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (show p ≤ 4 by omega)))
    omega
  let marks (i : Fin p) := (paths i).toFinset
  have lengths (i : Fin p) : (marks i).card = (paths i).length :=
    List.toFinset_card_of_nodup (simple i)
  obtain ⟨A, B, vBudget, iBudget, kept⟩ := rectanglePaths_quarter marks
    (by simpa only [Fintype.card_fin] using vEnough)
    (by simpa only [Fintype.card_fin] using iEnough)
  let quarter := restrictListPaths paths A B
  let m := ∑ i : B, (quarter i).length
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have mass : m = ∑ i : B, (rectanglePaths marks A B i).card := by
    apply sum_congr rfl
    intro i _
    rw [← List.toFinset_card_of_nodup (quarterSimple i), restrictListPaths_toFinset]
  simp only [lengths, ← mass] at kept
  have upperQuarter : m ≤ M := by
    rw [mass]
    exact (rectanglePaths_mass_le marks A B).trans (by simpa only [lengths] using upper)
  have aFit : A.card ≤ n/4 := by simpa only [Fintype.card_fin] using vBudget
  have bFit : B.card ≤ p/4 := by simpa only [Fintype.card_fin] using iBudget
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
    regularization_list_output_average_of_marked_component_rectangle
      paths simple allowed hn hp A B aFit bFit (room (Nat.lt_of_not_ge low) A B aFit bFit kept)
  change m ≤ 12*(∑ i, (clean i).length) at keep
  have lower : M ≤ 98*m := by omega
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega,
    bound.trans upperQuarter, caps⟩

/-- The retained-rectangle criterion transfers to distinct nonempty
input and output when the supplied paths are sublists of the input. -/
theorem regularization_literal_output_average_of_retained_quarter_marked_components
    {n p k : ℕ} {half : Bool} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (retained : (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length))
    (room : 392*max n p < (∑ i, (paths i).length) → markedComponentRectanglesRoom kept k) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 21168*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  have keptSimple (i) := (sub i).nodup (valid i).2
  have keptAllowed := localOrderAdmissible_of_sublist (fun i => (valid i).2) sub allowed
  have upper : (∑ i, (kept i).length) ≤ ∑ i, (paths i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, keep, bound, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (retention := 1176)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense
      (fun long => regularization_list_output_average_of_retained_quarter_marked_components
        kept keptSimple keptAllowed hn hp dense long retained upper room)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, keep, bound, caps⟩

end OnlineReachabilityPreservers
