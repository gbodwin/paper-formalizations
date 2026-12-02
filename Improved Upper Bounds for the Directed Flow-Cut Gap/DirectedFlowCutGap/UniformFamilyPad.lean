import DirectedFlowCutGap.WeakDecompositionPositiveArcCount

/-! Synchronize the lengths of short uniform families without introducing
any new members or increasing an inclusion frequency by more than two. -/
namespace DirectedFlowCutGap.UniformFamilyPad

def repeatTo {A : Type*} (xs : List A) (length : Nat) : List A :=
  ((List.replicate (length / xs.length + 1) xs).flatten).take length

theorem repeatTo_member {A : Type*} {xs : List A} {length : Nat} {x : A}
    (member : x ∈ repeatTo xs length) : x ∈ xs := by
  obtain ⟨ys, listed, within⟩ := List.mem_flatten.mp ((List.take_sublist _ _).subset member)
  have same : ys = xs := (List.mem_replicate.mp listed).2
  exact same ▸ within

private theorem repeatedLength {A : Type*} (xs : List A) (length : Nat) :
    ((List.replicate (length / xs.length + 1) xs).flatten).length =
      (length / xs.length + 1) * xs.length := by
  simp [List.length_flatten]

theorem repeatTo_length {A : Type*} (xs : List A) (length : Nat) (existsMember : 0 < xs.length) :
    (repeatTo xs length).length = length := by
  unfold repeatTo
  rw [List.length_take, repeatedLength, min_eq_left]
  calc
    length = xs.length * (length / xs.length) + length % xs.length := (Nat.div_add_mod ..).symm
    _ ≤ xs.length * (length / xs.length) + xs.length :=
      Nat.add_le_add_left (Nat.mod_lt length existsMember).le _
    _ = (length / xs.length + 1) * xs.length := by ring

theorem repeatTo_frequency {A : Type*} (xs : List A) (length : Nat) (p : A → Bool)
    (existsMember : 0 < xs.length) (fits : xs.length ≤ length) :
    ((repeatTo xs length).countP p : ℝ) / (length : ℝ) ≤ 2 * ((xs.countP p : ℝ) / (xs.length : ℝ)) := by
  let copies := length / xs.length + 1
  have visits : (repeatTo xs length).countP p ≤ copies * xs.countP p := calc
    _ ≤ ((List.replicate copies xs).flatten).countP p := (List.take_sublist _ _).countP_le
    _ = _ := by simp [List.countP_flatten]
  have width : copies * xs.length ≤ 2 * length := by
    have quot : (length / xs.length) * xs.length ≤ length := Nat.div_mul_le_self _ _
    calc
      _ = (length / xs.length) * xs.length + xs.length := by unfold copies; ring
      _ ≤ length + length := Nat.add_le_add quot fits
      _ = _ := by ring
  have realCopies : (copies : ℝ) * (xs.length : ℝ) ≤ 2 * (length : ℝ) := by exact_mod_cast width
  have positiveLen : (0 : ℝ) < length := Nat.cast_pos.mpr (existsMember.trans_le fits)
  have positiveOriginal : (0 : ℝ) < xs.length := Nat.cast_pos.mpr existsMember
  calc
    ((repeatTo xs length).countP p : ℝ) / (length : ℝ) ≤
        ((copies : ℝ) * (xs.countP p : ℝ)) / (length : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast visits) positiveLen.le
    _ ≤ 2 * ((xs.countP p : ℝ) / (xs.length : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ positiveLen positiveOriginal]
      calc
        (copies : ℝ) * (xs.countP p : ℝ) * xs.length =
            ((copies : ℝ) * (xs.length : ℝ)) * (xs.countP p : ℝ) := by ring
        _ ≤ (2 * (length : ℝ)) * (xs.countP p : ℝ) :=
          mul_le_mul_of_nonneg_right realCopies (by positivity)
        _ = _ := by ring

end DirectedFlowCutGap.UniformFamilyPad
