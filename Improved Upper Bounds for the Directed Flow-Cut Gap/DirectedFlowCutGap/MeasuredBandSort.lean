import DirectedFlowCutGap.RecordedSortLogBudget
import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.MeasuredPathMembership
import Mathlib.Data.Finset.Sort

/-! Sort only actual breakpoint representatives, using their range to pay
for each binary comparison. -/
namespace DirectedFlowCutGap.MeasuredBandSort

open scoped List
open BinaryArithmetic (lessEqual lessEqual_spec)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)

private def compare {period : Nat} (a b : Fin period) : Bool × Nat :=
  let x := encode a.val
  let y := encode b.val
  let ordered := lessEqual x.1 y.1
  (ordered.1,x.2+y.2+ordered.2+4)

private theorem compare_value {period : Nat} (a b : Fin period) :
    (compare a b).1 = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compare,lessEqual_spec,encode_value,decide_eq_true_eq,Fin.le_def]

def comparisonBudget (width : Nat) : Nat := 32*(width+1)^2+17*(width+1)+4

private theorem compare_paid {period width : Nat} (a b : Fin period) (fits : period.size ≤ width) :
    (compare a b).2 ≤ comparisonBudget width := by
  let x := encode a.val
  let y := encode b.val
  have aSize := (Nat.size_le_size a.isLt.le).trans fits
  have bSize := (Nat.size_le_size b.isLt.le).trans fits
  have widthX : x.1.length ≤ width := by simpa only [x,encode_bits,Nat.size_eq_bits_len] using aSize
  have widthY : y.1.length ≤ width := by simpa only [y,encode_bits,Nat.size_eq_bits_len] using bSize
  have left := (encode_paid a.val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right aSize 1) 2))
  have right := (encode_paid b.val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bSize 1) 2))
  have relation := (lessEqual_spec x.1 y.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le widthX widthY) 1))
  change x.2 ≤ _ at left
  change y.2 ≤ _ at right
  change x.2+y.2+(lessEqual x.1 y.1).2+4 ≤ _
  unfold comparisonBudget
  omega

def sort {period : Nat} (points : List (Fin period)) :
    List (Fin period) × Nat := RecordedSort.sort compare points

theorem sort_value {period : Nat} (points : List (Fin period)) :
    (sort points).1 = points.mergeSort (fun a b => decide (a ≤ b)) := by
  have same : (fun a b : Fin period => (compare a b).1) = (fun a b => decide (a ≤ b)) :=
    funext fun a => funext fun b => compare_value a b
  rw [← same]
  exact (RecordedSort.sort_spec compare (comparisonBudget period.size)
    (fun a b => compare_paid a b le_rfl) points).1

theorem sort_paid {period width : Nat} (points : List (Fin period)) (fits : period.size ≤ width) :
    (sort points).2 ≤ RecordedSortLogBudget.budget points.length (comparisonBudget width) :=
  RecordedSortLogBudget.sort_paid compare _ (fun a b => compare_paid a b fits) points

open MeasuredPathMembership (sameVertex sameVertex_value sameVertex_charge vertexComparisonWork)

private def compress {period : Nat} : List (Fin period) → List (Fin period) × Nat
  | [] => ([],1)
  | [a] => ([a],1)
  | a::b::tail =>
    let same := sameVertex a b
    let rest := compress (b::tail)
    (if same.1 then rest.1 else a::rest.1,same.2+rest.2+4)

private theorem compress_sublist {period : Nat} (items : List (Fin period)) :
    (compress items).1 <+ items := by
  match items with
  | [] => rfl
  | [a] => rfl
  | a::b::tail =>
    have rest := compress_sublist (b::tail)
    simp only [compress]
    split
    · exact rest.cons _
    · exact rest.cons_cons _
termination_by items.length

private theorem compress_members {period : Nat} (items : List (Fin period)) :
    (compress items).1.toFinset = items.toFinset := by
  match items with
  | [] => rfl
  | [a] => rfl
  | a::b::tail =>
    have rest := compress_members (b::tail)
    simp only [compress]
    split
    · rename_i same
      have eq := (sameVertex_value _ _).mp same
      subst a
      rw [rest]
      simp
    · simpa only [List.toFinset_cons] using congrArg (insert a) rest
termination_by items.length

private theorem compress_nodup {period : Nat} (items : List (Fin period))
    (sorted : items.Pairwise (· ≤ ·)) : (compress items).1.Nodup := by
  match items with
  | [] => simp [compress]
  | [a] => simp [compress]
  | a::b::tail =>
    have order := List.pairwise_cons.mp sorted
    have rest := compress_nodup (b::tail) order.2
    simp only [compress]
    split
    · exact rest
    · rename_i different
      refine List.nodup_cons.mpr ⟨?_,rest⟩
      intro included
      have actual := (compress_sublist (b::tail)).subset included
      have aBeforeB := order.1 b List.mem_cons_self
      have bBeforeA : b ≤ a := by
        rcases List.mem_cons.mp actual with same | later
        · exact same ▸ le_rfl
        · exact (List.pairwise_cons.mp order.2).1 a later
      exact different ((sameVertex_value _ _).mpr (le_antisymm aBeforeB bBeforeA))
termination_by items.length

private theorem compress_paid {period width : Nat} (items : List (Fin period))
    (fits : period.size ≤ width) :
    (compress items).2 ≤ items.length*(vertexComparisonWork width+4)+1 := by
  match items with
  | [] => simp [compress]
  | [a] => simp [compress]
  | a::b::tail =>
    have comparison := sameVertex_charge a b ((Nat.size_le_size a.isLt.le).trans fits)
      ((Nat.size_le_size b.isLt.le).trans fits)
    have rest := compress_paid (b::tail) fits
    simp only [compress,List.length_cons,Nat.add_mul,Nat.one_mul] at rest ⊢
    omega
termination_by items.length

/-- Keep exactly the original set of representatives in increasing order. -/
def uniqueSorted {period : Nat} (points : List (Fin period)) :
    List (Fin period) × Nat :=
  let sorted := sort points
  let unique := compress sorted.1
  (unique.1,sorted.2+unique.2+4)

theorem uniqueSorted_value {period : Nat} (points : List (Fin period)) :
    (uniqueSorted points).1 = points.toFinset.sort := by
  have ordered : (sort points).1.Pairwise (· ≤ ·) := by
    rw [sort_value]
    exact List.pairwise_mergeSort' (· ≤ ·) points
  have nodup := compress_nodup (sort points).1 ordered
  have order : (compress (sort points).1).1.Pairwise (· ≤ ·) :=
    List.Pairwise.sublist (compress_sublist (sort points).1) ordered
  have support : (compress (sort points).1).1.toFinset = points.toFinset := by
    rw [compress_members,sort_value]
    ext p
    simp only [List.mem_toFinset,List.mem_mergeSort]
  dsimp only [uniqueSorted]
  rw [← support]
  exact ((List.toFinset_sort (· ≤ ·) nodup).mpr order).symm

theorem uniqueSorted_paid {period width : Nat} (points : List (Fin period)) (fits : period.size ≤ width) :
    (uniqueSorted points).2 ≤ RecordedSortLogBudget.budget points.length (comparisonBudget width)+
      points.length*(vertexComparisonWork width+4)+5 := by
  have sortFee := sort_paid points fits
  have removeFee := compress_paid (sort points).1 fits
  have len : (sort points).1.length = points.length := by rw [sort_value,List.length_mergeSort]
  rw [len] at removeFee
  unfold uniqueSorted
  dsimp only
  omega

end DirectedFlowCutGap.MeasuredBandSort
