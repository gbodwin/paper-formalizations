import DirectedFlowCutGap.MeasuredResidualClusterPreparation
import DirectedFlowCutGap.MeasuredResidualLabelClass

/-! Run the residual certificate with reached binary comparisons and
metered counts on a retained residual Boolean adjacency. -/
namespace DirectedFlowCutGap.MeasuredResidualClusterCertificate

open BinaryArithmetic (Bits value compare_spec lessEqual lessEqual_spec)
open BinaryFractionalWalkOracle (Adjacency)
open AutomaticCertifiedResidualCluster (residualFlags)
open MeasuredResidualLabelClass (labelEqual labelEqual_spec compareBudget classSize classSize_spec)
open MeasuredResidualDegreeCount (outDegree outDegree_spec inDegree inDegree_spec)

private def classCard {n : ℕ} (labels : Vector (Fin n) n) (s : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin n => labels[t.val] = labels[s.val]).card

private def outCard {n : ℕ} (residual : Adjacency n) (s : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin n => residual[s.val][t.val] = true).card

private def inCard {n : ℕ} (residual : Adjacency n) (s : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin n => residual[t.val][s.val] = true).card

private def localCheck {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n)
    (limitWord : Bits) (s : Fin n) : Bool × ℕ :=
  let classCount := classSize labels s
  let outward := outDegree residual s
  let inward := inDegree residual s
  let small := lessEqual classCount.1 limitWord
  let left := BinaryArithmetic.compare classCount.1 (false::outward.1)
  let right := BinaryArithmetic.compare classCount.1 (false::inward.1)
  (small.1 || (left.less && right.less),
    classCount.2 + outward.2 + inward.2 + small.2 + left.steps + right.steps + 4)

def localBudget (n width : ℕ) : ℕ :=
  MeasuredResidualDegreeCount.budget n (compareBudget n) +
    (7 + MeasuredResidualDegreeCount.budget n 7) + MeasuredResidualDegreeCount.budget n 14 +
    17*(max n width+1) + 32*(n+2) + 4

private theorem localCheck_spec {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n)
    (limitWord : Bits) (s : Fin n) :
    ((localCheck residual labels limitWord s).1 = true ↔
      classCard labels s ≤ value limitWord ∨
        (classCard labels s < 2*outCard residual s ∧ classCard labels s < 2*inCard residual s)) ∧
    (localCheck residual labels limitWord s).2 ≤ localBudget n limitWord.length := by
  obtain ⟨sameClass, classWidth, classFee⟩ := classSize_spec labels s
  obtain ⟨sameOut, outWidth, outFee⟩ := outDegree_spec residual s
  obtain ⟨sameIn, inWidth, inFee⟩ := inDegree_spec residual s
  obtain ⟨small, smallFee⟩ := lessEqual_spec (classSize labels s).1 limitWord
  obtain ⟨left, _, leftFee⟩ := compare_spec (classSize labels s).1 (false::(outDegree residual s).1)
  obtain ⟨right, _, rightFee⟩ := compare_spec (classSize labels s).1 (false::(inDegree residual s).1)
  constructor
  · simp only [localCheck, Bool.or_eq_true, Bool.and_eq_true, small, left, right, sameClass,
      value, Bool.toNat_false, zero_add, sameOut, sameIn, classCard, outCard, inCard]
  · have smallBound :
        (lessEqual (classSize labels s).1 limitWord).2 ≤ 17*(max n limitWord.length+1) :=
      smallFee.trans (by gcongr)
    have leftWidth : max (classSize labels s).1.length (false::(outDegree residual s).1).length ≤ n+1 :=
      max_le (classWidth.trans (Nat.le_succ n)) (by simpa only [List.length_cons] using Nat.succ_le_succ outWidth)
    have rightWidth : max (classSize labels s).1.length (false::(inDegree residual s).1).length ≤ n+1 :=
      max_le (classWidth.trans (Nat.le_succ n)) (by simpa only [List.length_cons] using Nat.succ_le_succ inWidth)
    have leftBound := leftFee.trans (Nat.mul_le_mul_left 16 (Nat.succ_le_succ leftWidth))
    have rightBound := rightFee.trans (Nat.mul_le_mul_left 16 (Nat.succ_le_succ rightWidth))
    unfold localCheck localBudget
    dsimp only
    omega

private def crossingRead {n : ℕ} (row : Vector Bool n) (labels : Vector (Fin n) n) (s t : Fin n) : Bool × ℕ :=
  let arc := EncodedArrayStorage.readCallback row t
  let same := labelEqual labels s t
  (!arc.1 || same.1, arc.2 + same.2 + 2)

private def crossingCheck {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n) (s : Fin n) : Bool × ℕ :=
  let row := EncodedArrayStorage.readCallback residual s
  let visits := (List.finRange n).map (crossingRead row.1 labels s)
  (visits.all Prod.fst, row.2 + (visits.map Prod.snd).sum + (4*n+4))

def crossingBudget (n : ℕ) : ℕ := 7 + n*(7+compareBudget n+2) + (4*n+4)

private theorem crossingCheck_spec {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n) (s : Fin n) :
    ((crossingCheck residual labels s).1 = true ↔
      ∀ t : Fin n, residual[s.val][t.val] = true → labels[s.val] = labels[t.val]) ∧
    (crossingCheck residual labels s).2 ≤ crossingBudget n := by
  constructor
  · simp only [crossingCheck, crossingRead, EncodedArrayStorage.readCallback, List.all_map, List.all_eq_true,
      List.mem_finRange, Function.comp_def, forall_const, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro valid t arc
      rcases valid t with absent | equal
      · simp [arc] at absent
      · exact of_decide_eq_true ((labelEqual_spec labels s t).1.symm.trans equal)
    · intro valid t
      cases arc : residual[s.val][t.val] with
      | false => exact Or.inl rfl
      | true => exact Or.inr ((labelEqual_spec labels s t).1.trans (decide_eq_true (valid t arc)))
  · let fees := ((List.finRange n).map (crossingRead residual[s.val] labels s)).map Prod.snd
    have each (fee : ℕ) (member : fee ∈ fees) : fee ≤ 7+compareBudget n+2 := by
      obtain ⟨sample, occurs, rfl⟩ := List.mem_map.mp member
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp occurs
      exact Nat.add_le_add_right (Nat.add_le_add_left (labelEqual_spec labels s t).2 7) 2
    have sum := List.sum_le_length_nsmul fees _ each
    have count : fees.length = n := by simp [fees]
    rw [count, nsmul_eq_mul] at sum
    exact Nat.add_le_add_right (Nat.add_le_add_left sum _) _

private def checkRow {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n)
    (limitWord : Bits) (s : Fin n) : Bool × ℕ :=
  let classes := crossingCheck residual labels s
  let sizes := localCheck residual labels limitWord s
  (classes.1 && sizes.1, classes.2 + sizes.2 + 2)

def checkRetained {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n) (limit : ℕ) : Bool × ℕ :=
  let limitWord := DirectNaturalView.encode (limit+1)
  let checked := (List.finRange n).map (checkRow residual labels limitWord.1)
  (checked.all Prod.fst, limitWord.2 + (checked.map Prod.snd).sum + (4*n+4))

def budget (n limit : ℕ) : ℕ :=
  16*((limit+1).size+1)^2 + n*(crossingBudget n + localBudget n (limit+1).size+2) + (4*n+4)

theorem checkRetained_paid {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n) (limit : ℕ) :
    (checkRetained residual labels limit).2 ≤ budget n limit := by
  let word := DirectNaturalView.encode (limit+1)
  have size : word.1.length = (limit+1).size := by
    simp only [word, DirectNaturalView.encode_eq, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len]
  have wordFee : word.2 ≤ 16*((limit+1).size+1)^2 := by
    simp only [word, DirectNaturalView.encode_eq]
    exact BinaryNaturalView.encode_paid _
  let fees := ((List.finRange n).map (checkRow residual labels word.1)).map Prod.snd
  have each (fee : ℕ) (member : fee ∈ fees) : fee ≤ crossingBudget n + localBudget n (limit+1).size+2 := by
    obtain ⟨sample, occurs, rfl⟩ := List.mem_map.mp member
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp occurs
    have localFee := (localCheck_spec residual labels word.1 s).2
    rw [size] at localFee
    exact Nat.add_le_add_right (Nat.add_le_add (crossingCheck_spec residual labels s).2 localFee) 2
  have sum := List.sum_le_length_nsmul fees _ each
  have count : fees.length = n := by simp [fees]
  rw [count, nsmul_eq_mul] at sum
  exact Nat.add_le_add_right (Nat.add_le_add wordFee sum) _

private theorem checkRetained_spec {n : ℕ} (residual : Adjacency n) (labels : Vector (Fin n) n) (limit : ℕ) :
    (checkRetained residual labels limit).1 = true ↔
      (∀ s t : Fin n, residual[s.val][t.val] = true → labels[s.val] = labels[t.val]) ∧
      (∀ s : Fin n, classCard labels s ≤ limit+1 ∨
        (classCard labels s < 2*outCard residual s ∧ classCard labels s < 2*inCard residual s)) := by
  simp only [checkRetained, checkRow, List.all_map, List.all_eq_true, List.mem_finRange,
    Function.comp_def, forall_const, Bool.and_eq_true, forall_and,
    (crossingCheck_spec residual labels _).1, (localCheck_spec residual labels _ _).1,
    DirectNaturalView.encode_eq, BinaryNaturalView.encode_value]

theorem checkRetained_refines {n : ℕ} (A paid : Adjacency n) (labels : Vector (Fin n) n) (limit : ℕ) :
    (checkRetained (residualFlags A paid) labels limit).1 =
      CertifiedResidualClusterGuard.checkFlags A paid (fun v => labels[v.val]) limit := by
  apply Bool.eq_iff_iff.mpr
  rw [checkRetained_spec]
  simp only [classCard, outCard, inCard, residualFlags, Vector.getElem_ofFn]
  exact ⟨fun accepted => decide_eq_true accepted, fun accepted => of_decide_eq_true accepted⟩

end DirectedFlowCutGap.MeasuredResidualClusterCertificate
