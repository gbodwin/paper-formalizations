import DirectedFlowCutGap.RecordedSort

/-! The recorded merge fees and list work are linear per balanced level. -/
namespace DirectedFlowCutGap.RecordedSortLogBudget

open List.MergeSort.Internal (splitInTwo)
open RecordedSort (sort sort_spec)

def budget (count cap : Nat) : Nat :=
  (cap+40) * (max 1 count * (count.size+1))

private theorem level_bound {A : Type} (compare : A → A → Bool × Nat) (cap : Nat)
    (bounded : ∀ a b, (compare a b).2 ≤ cap) (height : Nat)
    (items : List A) (within : items.length ≤ 2^height) :
    (sort compare items).2 ≤ (cap+40)*(max 1 items.length*(height+1)) := by
  induction height generalizing items with
  | zero =>
    cases items with
    | nil => simp [sort]
    | cons a rest =>
      cases rest with
      | nil => simp [sort]
      | cons _ _ => simp at within
  | succ height ih =>
    cases items with
    | nil =>
      simp only [sort, List.length_nil, max_eq_left (Nat.zero_le 1), Nat.one_mul]
      have paid := Nat.mul_le_mul_left (cap+40) (show 1 ≤ height+1+1 by omega)
      omega
    | cons a tail =>
      cases tail with
      | nil =>
        simp only [sort,List.length_singleton,max_self,Nat.one_mul]
        have paid := Nat.mul_le_mul_left (cap+40) (show 1 ≤ height+1+1 by omega)
        omega
      | cons b rest =>
        let items := a :: b :: rest
        let split := splitInTwo ⟨items,rfl⟩
        have leftLen := split.1.2
        have rightLen := split.2.2
        have nonemptyLeft : 1 ≤ split.1.1.length := by rw [leftLen]; simp [items]; omega
        have nonemptyRight : 1 ≤ split.2.1.length := by rw [rightLen]; simp [items]; omega
        have lengthBoth : split.1.1.length+split.2.1.length = items.length := by
          rw [leftLen,rightLen]; omega
        have withinPower : items.length ≤ 2^height*2 := by
          simpa only [Nat.pow_succ] using within
        have leftWithin : split.1.1.length ≤ 2^height := by rw [leftLen]; omega
        have rightWithin : split.2.1.length ≤ 2^height := by rw [rightLen]; omega
        let left := sort compare split.1.1
        let right := sort compare split.2.1
        let merged := RecordedMerge.merge compare left.1 right.1
        have leftPaid : left.2 ≤ (cap+40)*(split.1.1.length*(height+1)) := by
          simpa only [max_eq_right nonemptyLeft] using ih split.1.1 leftWithin
        have rightPaid : right.2 ≤ (cap+40)*(split.2.1.length*(height+1)) := by
          simpa only [max_eq_right nonemptyRight] using ih split.2.1 rightWithin
        have leftSize : left.1.length = split.1.1.length := by
          unfold left
          rw [(sort_spec compare cap bounded split.1.1).1, List.length_mergeSort]
        have rightSize : right.1.length = split.2.1.length := by
          unfold right
          rw [(sort_spec compare cap bounded split.2.1).1, List.length_mergeSort]
        have mergePaid : merged.2 ≤ items.length*(cap+6)+4 := by
          simpa only [leftSize,rightSize,lengthBoth] using
            (RecordedMerge.merge_spec compare cap bounded left.1 right.1).2
        have more : 2 ≤ items.length := by simp [items]
        have layout : merged.2+16*items.length+8 ≤ (cap+40)*items.length := by
          rw [Nat.add_mul, Nat.mul_comm cap items.length]
          rw [Nat.mul_add] at mergePaid
          omega
        have current : sort compare items = (merged.1,left.2+right.2+merged.2+16*items.length+8) := by
          change sort compare (a::b::rest) = _
          rw [sort]
        change (sort compare items).2 ≤ _
        rw [current, max_eq_right (show 1 ≤ items.length by omega)]
        have joined := Nat.add_le_add (Nat.add_le_add leftPaid rightPaid) layout
        have charge : (cap+40)*(split.1.1.length*(height+1))+
            (cap+40)*(split.2.1.length*(height+1))+(cap+40)*items.length =
            (cap+40)*(items.length*(height+1+1)) := by
          rw [← Nat.mul_add, ← Nat.add_mul, lengthBoth, ← Nat.mul_add, ← Nat.mul_succ]
        rw [charge] at joined
        exact le_trans (by omega) joined

theorem sort_paid {A : Type} (compare : A → A → Bool × Nat) (cap : Nat)
    (bounded : ∀ a b, (compare a b).2 ≤ cap) (items : List A) :
    (sort compare items).2 ≤ budget items.length cap := by
  have powered : items.length ≤ 2^items.length.size :=
    (Nat.size_le.mp (Nat.le_refl items.length.size)).le
  exact level_bound compare cap bounded items.length.size items powered

end DirectedFlowCutGap.RecordedSortLogBudget
