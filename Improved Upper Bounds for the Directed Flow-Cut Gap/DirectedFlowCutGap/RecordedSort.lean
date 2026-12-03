import DirectedFlowCutGap.RecordedMerge

/-! Stable sorting with an explicit comparison ledger and a size allowance
for the reached length, split and list operations. -/
namespace DirectedFlowCutGap.RecordedSort

open List.MergeSort.Internal (splitInTwo)

set_option backward.isDefEq.respectTransparency false in
def sort {A : Type} (compare : A → A → Bool × Nat) : List A → List A × Nat
  | [] => ([],4)
  | [a] => ([a],4)
  | a :: b :: rest =>
    let split := splitInTwo ⟨a :: b :: rest,rfl⟩
    have := by simpa using split.1.2
    have := by simpa using split.2.2
    let left := sort compare split.1.1
    let right := sort compare split.2.1
    let joined := RecordedMerge.merge compare left.1 right.1
    (joined.1,left.2+right.2+joined.2+16*(a :: b :: rest).length+8)
termination_by items => items.length

def budget (count cap : Nat) : Nat := (cap+40)*(2*(count^2+count+1))

private theorem pack (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2*(a^2+a+1)+2*(b^2+b+1)+(a+b) ≤ 2*((a+b)^2+(a+b)+1) := by
  have left : a ≤ a*b := by simpa using Nat.mul_le_mul_left a hb
  have right : b ≤ a*b := by simpa using Nat.mul_le_mul_right b ha
  have larger : 2 ≤ a+b := by omega
  nlinarith

set_option backward.isDefEq.respectTransparency false in
theorem sort_spec {A : Type} (compare : A → A → Bool × Nat) (cap : Nat)
    (bounded : ∀ a b, (compare a b).2 ≤ cap) (items : List A) :
    (sort compare items).1 = items.mergeSort (fun a b => (compare a b).1) ∧
      (sort compare items).2 ≤ budget items.length cap := by
  cases items with
  | nil => simp [sort,budget]; omega
  | cons a tail =>
    cases tail with
    | nil => simp [sort,budget]; omega
    | cons b rest =>
      let items := a :: b :: rest
      let splits := splitInTwo ⟨items,rfl⟩
      have leftLen := splits.1.2
      have rightLen := splits.2.2
      have leftSmall : splits.1.1.length < items.length := by
        rw [leftLen]; simp [items]; omega
      have rightSmall : splits.2.1.length < items.length := by
        rw [rightLen]; simp [items]; omega
      have leftNonempty : 1 ≤ splits.1.1.length := by
        rw [leftLen]; simp [items]; omega
      have rightNonempty : 1 ≤ splits.2.1.length := by
        rw [rightLen]; simp [items]; omega
      have totalLength : splits.1.1.length + splits.2.1.length = items.length := by
        rw [leftLen,rightLen]; omega
      let left := sort compare splits.1.1
      let right := sort compare splits.2.1
      let joined := RecordedMerge.merge compare left.1 right.1
      have first := sort_spec compare cap bounded splits.1.1
      have second := sort_spec compare cap bounded splits.2.1
      have joinedGood := RecordedMerge.merge_spec compare cap bounded left.1 right.1
      change (sort compare items).1 = items.mergeSort (fun a b => (compare a b).1) ∧
        (sort compare items).2 ≤ budget items.length cap
      have unfoldSort : sort compare items =
          (joined.1,left.2+right.2+joined.2+16*items.length+8) := by
        change sort compare (a :: b :: rest) = _
        rw [sort]
      rw [unfoldSort]
      constructor
      · change joined.1 = (a :: b :: rest).mergeSort (fun a b => (compare a b).1)
        rw [List.mergeSort]
        change joined.1 = List.merge (splits.1.1.mergeSort _) (splits.2.1.mergeSort _) _
        exact joinedGood.1.trans (congrArg₂ (fun x y => List.merge x y (fun a b => (compare a b).1)) first.1 second.1)
      · change left.2+right.2+joined.2+16*items.length+8 ≤ budget items.length cap
        have lLen : left.1.length = splits.1.1.length := by
          change (sort compare splits.1.1).1.length = _
          rw [first.1,List.length_mergeSort]
        have rLen : right.1.length = splits.2.1.length := by
          change (sort compare splits.2.1).1.length = _
          rw [second.1,List.length_mergeSort]
        have joinPaid : joined.2 ≤ items.length*(cap+6)+4 := by
          simpa only [lLen,rLen,totalLength] using joinedGood.2
        have layout : joined.2+16*items.length+8 ≤ (cap+40)*items.length := by
          have enough : 2 ≤ items.length := by simp [items]
          rw [Nat.add_mul, Nat.mul_comm cap items.length]
          rw [Nat.mul_add] at joinPaid
          omega
        have packed := Nat.mul_le_mul_left (cap+40) (pack _ _ leftNonempty rightNonempty)
        rw [totalLength, Nat.mul_add, Nat.mul_add] at packed
        have combined := Nat.add_le_add (Nat.add_le_add first.2 second.2) layout
        have combinedExact : left.2+right.2+(joined.2+16*items.length+8) ≤
          budget splits.1.1.length cap + budget splits.2.1.length cap + (cap+40)*items.length := combined
        unfold budget at combinedExact ⊢
        omega
termination_by items.length

end DirectedFlowCutGap.RecordedSort
