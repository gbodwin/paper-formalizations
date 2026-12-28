import RestorableShortestPaths.DelaySchedule
import Mathlib.Algebra.BigOperators.Intervals

/-! # Quantizing the distribution of a minimum

A bucket is selected from the cumulative count strictly below a word.
For an arbitrary histogram, each bucket has its fair share of mass plus
at most one atom. The argument is integer arithmetic throughout.
-/

namespace RestorableShortestPaths.Schedule.Buckets

def below (w : Nat → Nat) (i : Nat) := ∑ j ∈ Finset.range i, w j
def slot (w : Nat → Nat) (Q N i : Nat) := Q * below w i / N

theorem prefix_succ (w : Nat → Nat) (i : Nat) :
    below w (i+1) = below w i+w i := Finset.sum_range_succ ..

/-- A finite set selected by its cumulative slot need not be contiguous
for this estimate; the interval between its extremes only adds mass. -/
theorem size (w : Nat → Nat) (Q N z A : Nat) (s : Finset Nat) (hN : 0 < N)
    (hs : ∀ i ∈ s, slot w Q N i = z) (ha : ∀ i ∈ s, w i ≤ A) :
    Q*(∑ i ∈ s, w i) ≤ N+Q*A := by
  classical
  by_cases h : s.Nonempty
  · let l := s.min' h
    let u := s.max' h
    have hl : l ∈ s := Finset.min'_mem _ _
    have hu : u ∈ s := Finset.max'_mem _ _
    have hsub : s ⊆ Finset.Ico l (u+1) := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hi,Nat.lt_succ_of_le (Finset.le_max' _ _ hi)⟩
    have hsum : below w l + ∑ i ∈ s, w i ≤ below w u + w u := by
      have he : below w l + ∑ i ∈ Finset.Ico l (u+1), w i = below w (u+1) :=
        Finset.sum_range_add_sum_Ico w ((Finset.min'_le _ _ hu).trans (Nat.le_succ _))
      rw [prefix_succ] at he
      exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) _).trans he.le
    have hlo := Nat.div_mul_le_self (Q*below w l) N
    have hhi := Nat.lt_mul_div_succ (Q*below w u) hN
    change slot w Q N l * N ≤ _ at hlo
    change _ < N*(slot w Q N u+1) at hhi
    rw [hs l hl] at hlo
    rw [hs u hu,Nat.mul_succ,Nat.mul_comm N z] at hhi
    have hw := Nat.mul_le_mul_left Q hsum
    rw [Nat.mul_add,Nat.mul_add] at hw
    have hw' := Nat.mul_le_mul_left Q (ha u hu)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

variable {h N : Nat} [NeZero h] [NeZero N]

def minimum (a : Fin h → Fin N) := (Finset.univ.image a).min' (Finset.univ_nonempty.image _)

omit [NeZero N] in
theorem attained (a : Fin h → Fin N) : ∃ i, a i = minimum a := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image a) (Finset.univ_nonempty.image _))
  exact ⟨i,hi⟩

def mass (h N : Nat) [NeZero h] (j : Nat) :=
  (Finset.univ.filter fun a : Fin h → Fin N => (minimum a).val = j).card

omit [NeZero N] in
theorem mass_bound (j : Fin N) : mass h N j.val ≤ h*N^(h-1) := by
  let A (i : Fin h) := Finset.univ.filter fun a : Fin h → Fin N => a i = j
  have ht (i : Fin h) : (A i).card = N^(h-1) := by
    have he := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin N)) i
      (Finset.mem_univ j)
    simpa only [A,Fintype.piFinset_univ,Finset.card_univ,Fintype.card_fin] using he
  have hs : (Finset.univ.filter fun a : Fin h → Fin N => (minimum a).val = j.val) ⊆
      Finset.univ.biUnion A := by
    intro a ha
    obtain ⟨i,hi⟩ := attained a
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi.trans (Fin.ext (Finset.mem_filter.mp ha).2)⟩⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le.trans
  simp [ht]

/-- The offset assigned to a word is monotone in its value. Thus a process
can take the smallest word before quantizing, even as its valid copies vary. -/
def delay (h N Q : Nat) [NeZero h] (j : Fin N) := slot (mass h N) Q (N^h) j.val

omit [NeZero N] in
theorem delay_mono (Q : Nat) {x y : Fin N} (he : x ≤ y) :
    delay h N Q x ≤ delay h N Q y := by
  unfold delay slot below
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum_of_subset (Finset.range_mono he)

theorem bucket_minimum (Q z : Nat) :
    Q*(Finset.univ.filter (fun a : Fin h → Fin N => delay h N Q (minimum a) = z)).card ≤
      N^h+Q*(h*N^(h-1)) := by
  classical
  let s := (Finset.range N).filter (fun j => slot (mass h N) Q (N^h) j = z)
  have hb := size (mass h N) Q (N^h) z (h*N^(h-1)) s (pow_pos (NeZero.pos _) _)
    (fun _ hj => (Finset.mem_filter.mp hj).2)
    (fun j hj => mass_bound (h := h) (⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩ : Fin N))
  have hi := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin h → Fin N)) s
    (fun a => (minimum a).val)
  change ∑ j ∈ s, mass h N j = _ at hi
  rw [hi] at hb
  have he : (Finset.univ.filter (fun a : Fin h → Fin N => (minimum a).val ∈ s)) =
      Finset.univ.filter (fun a : Fin h → Fin N => delay h N Q (minimum a) = z) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,s,Finset.mem_range,delay]
    exact ⟨fun hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩,
      fun hh => ⟨(minimum a).isLt,(Finset.mem_filter.mp hh).2⟩⟩
  rw [he] at hb
  exact hb

theorem delay_bound (Q : Nat) (j : Fin N) : delay h N Q j ≤ Q := by
  classical
  have he := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin h → Fin N))
    (Finset.range j.val) (fun a => (minimum a).val)
  have ht : below (mass h N) j.val ≤ N^h := by
    unfold below mass
    rw [he]
    exact (Finset.card_le_card (Finset.filter_subset ..)).trans (by simp)
  exact (Nat.div_le_div_right (Nat.mul_le_mul_left Q ht)).trans
    (by rw [Nat.mul_div_cancel _ (pow_pos (NeZero.pos N) h)])

end RestorableShortestPaths.Schedule.Buckets
