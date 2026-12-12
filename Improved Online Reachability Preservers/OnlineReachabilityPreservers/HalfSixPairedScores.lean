import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! Pack endpoints whose two scores both miss their position block.
The two coordinate tags together must fit at the fine width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

variable {n p L W : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}

noncomputable def missedScorePositions (rows : Fin p → List (Fin n)) (i : Fin p) (W : ℕ) :=
  (rows i).toFinset.filter fun x =>
    rowStartRank rows i (RowArcStart rows i x) / W < (rows i).idxOf x / W ∧
    rowStartRank rows i (RowEarlyStart rows i x) / W < (rows i).idxOf x / W

private theorem encode_scores {a b : Fin n → ℕ} {s : Finset (Fin n)} {N q : ℕ}
    (fit : q*q ≤ N) (low : ∀ x ∈ s, a x < q ∧ b x < q) :
    ∃ tag : Fin n → Fin (N+1), ∀ x ∈ s, ∀ y ∈ s, tag x = tag y → a x = a y ∧ b x = b y := by
  have lt {x} (hx : x ∈ s) : a x*q + b x < N := calc
    _ < (a x+1)*q := by rw [add_mul,one_mul]; exact Nat.add_lt_add_left (low x hx).2 _
    _ ≤ N := (Nat.mul_le_mul_right _ (low x hx).1).trans fit
  let tag (x) : Fin (N+1) := ⟨min (a x*q+b x) N, Nat.lt_succ_of_le (min_le_right ..)⟩
  refine ⟨tag,?_⟩
  intro x hx y hy eq
  have same := congrArg Fin.val eq
  simp only [tag,min_eq_left (lt hx).le,min_eq_left (lt hy).le] at same
  have bound {u v} (hu : u ∈ s) (h : a u < a v) : a u*q + b u < a v*q := by
    have e := Nat.mul_le_mul_right q (show a u+1 ≤ a v from h)
    rw [add_mul,one_mul] at e
    have := (low u hu).2
    omega
  have h : a x = a y := by
    rcases lt_trichotomy (a x) (a y) with h|h|h
    · have := bound hx h; omega
    · exact h
    have := bound hy h; omega
  rw [h] at same
  exact ⟨h,Nat.add_left_cancel same⟩

private theorem avoid_missed {q : ℕ} (s : Finset (Fin n)) (z a : Fin n → ℕ)
    (bounds : ∀ x ∈ s, a x < z x ∧ z x ≤ q) :
    ∃ t ⊆ s, s.card ≤ 5*t.card ∧ ∀ x ∈ t, ∀ y ∈ t, z x ≠ a y := by
  let clip (u : ℕ) : Fin (q+1) := ⟨min u q,Nat.lt_succ_of_le (min_le_right ..)⟩
  obtain ⟨t,sub,h,near|far⟩ := exists_fifth_equal_or_cut s (clip ∘ z) (clip ∘ a)
  · refine ⟨t,sub,h,?_⟩
    intro x hx
    obtain ⟨lo,hi⟩ := bounds x (sub hx)
    have same := congrArg Fin.val (near x hx)
    simp only [Function.comp_apply,clip,min_eq_left hi,min_eq_left (lo.le.trans hi)] at same
    exact (lo.ne same.symm).elim
  exact ⟨t,sub,h,fun x hx y hy eq => far x hx y hy (congrArg clip eq)⟩

theorem paired_score_pack (simple : (rows i).Nodup) (pos : 0 < L)
    (fit : ((rows i).length/W)*((rows i).length/W) ≤ (rows i).length/L) :
    HalfSixRowPacking rows i L 2 125 (missedScorePositions rows i W).card := by
  let s := missedScorePositions rows i W
  let z (x : Fin n) := (rows i).idxOf x / W
  let a (x : Fin n) := rowStartRank rows i (RowArcStart rows i x) / W
  let b (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x) / W
  have h (x) (hx : x ∈ s) : a x < z x ∧ b x < z x := (mem_filter.mp hx).2
  have bound (x) : z x ≤ (rows i).length/W := Nat.div_le_div_right List.idxOf_le_length
  obtain ⟨tag,common⟩ := encode_scores (a := a) (b := b) (s := s) fit fun x hx =>
    ⟨(h x hx).1.trans_le (bound x),(h x hx).2.trans_le (bound x)⟩
  obtain ⟨t,sub,one,left⟩ := avoid_missed s z a fun x hx => ⟨(h x hx).1,bound x⟩
  obtain ⟨u,part,two,right⟩ := avoid_missed t z b fun x hx => ⟨(h x (sub hx)).2,bound x⟩
  have inside := part.trans sub
  have mono : Monotone (fun j : ℕ => j/W) := fun _ _ e => Nat.div_le_div_right e
  exact halfSixRowPacking_of_tag_or_avoidance (r := 25) simple pos u
    (inside.trans (filter_subset ..)) (show s.card ≤ 25*u.card by omega) tag
    (.inr ⟨_,mono,fun x hx y hy e => (common x (inside hx) y (inside hy) e).1,
      fun x hx y hy => left x (part hx) y (part hy)⟩)
    (.inr ⟨_,mono,fun x hx y hy e => (common x (inside hx) y (inside hy) e).2,right⟩)

end OnlineReachabilityPreservers
