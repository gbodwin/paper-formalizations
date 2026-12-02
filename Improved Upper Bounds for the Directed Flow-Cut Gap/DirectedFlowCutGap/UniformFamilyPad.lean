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

private theorem repeated_get {A : Type*} (xs : List A) (copies i : Nat)
    (inside : i < ((List.replicate copies xs).flatten).length) :
    ((List.replicate copies xs).flatten)[i]? = xs[i % xs.length]? := by
  induction copies generalizing i with
  | zero => simp at inside
  | succ copies ih =>
    simp only [List.replicate_succ, List.flatten_cons] at inside ⊢
    by_cases first : i < xs.length
    · rw [List.getElem?_append_left first, Nat.mod_eq_of_lt first]
    · have past := Nat.le_of_not_gt first
      rw [List.getElem?_append_right past]
      have rest : i - xs.length < ((List.replicate copies xs).flatten).length := by
        rw [List.length_append] at inside
        omega
      rw [ih _ rest, ← Nat.add_mod_right (i - xs.length) xs.length, Nat.sub_add_cancel past]

theorem repeatTo_lookup {A : Type*} (xs : List A) {T : Nat} (i : Fin T)
    (present : 0 < xs.length) :
    (repeatTo xs T)[i.val]? = xs[i.val % xs.length]? := by
  have length := repeatTo_length xs T present
  have inside : i.val < ((List.replicate (T / xs.length + 1) xs).flatten).length := by
    unfold repeatTo at length
    rw [List.length_take] at length
    have enoughCopies : T ≤ ((List.replicate (T / xs.length + 1) xs).flatten).length := by
      calc
        T = min T ((List.replicate (T / xs.length + 1) xs).flatten).length := length.symm
        _ ≤ _ := min_le_right _ _
    exact i.isLt.trans_le enoughCopies
  unfold repeatTo
  rw [List.getElem?_take, ite_eq_left i.isLt]
  exact repeated_get xs _ _ inside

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
