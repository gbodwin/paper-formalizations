import Spanning.SmallRegular

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

noncomputable def result3 (G : Graph (Vertex n)) (D C : K) (z : Choices n) :=
  if D^2 ≤ n then G else answer3 G ⌈D⌉₊ ⌈C⌉₊ z

noncomputable def result5 (G : Graph (Vertex n)) (D C : K) (z : Choices n) :=
  if D^3 < n then G else answer5 G ⌈D⌉₊ ⌈C⌉₊ z

def guarantee3 (G : Graph (Vertex n)) (D C r : K) (z : Choices n) :=
  let H := result3 G D C z
  let c := (⌈C⌉₊:K)
  Spanner G H 3 ∧ r*H.card ≤ (C^2+(c*c+426*c*(c+1))*Nat.clog 2 n)*(n:K)^2

def guarantee5 (G : Graph (Vertex n)) (D C r : K) (z : Choices n) :=
  let H := result5 G D C z
  let c := (⌈C⌉₊:K)
  Spanner G H 5 ∧ D*r*H.card ≤ D*r*n+(C^2+(c+1)*(426*c*Nat.clog 2 n)^2)*(n:K)^2

theorem translate3 (p : Parameters G D C r) {z : Choices n}
    (h : outcome G ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊ z) : guarantee3 G D C r z := by
  unfold guarantee3 result3
  dsimp only
  split
  · rename_i low
    have q := fallback_3 p low
    exact ⟨q.1,q.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))⟩
  · refine ⟨h.1,?_⟩
    have a := (Nat.cast_le (α := K)).mpr h.2
    push_cast at a
    apply (mul_le_mul_of_nonneg_right (Nat.le_ceil r) (Nat.cast_nonneg _)).trans
    exact a.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg C)) (by positivity))

theorem translate5 (p : Parameters G D C r) {z : Choices n}
    (h : outcome5 G ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊ z) : guarantee5 G D C r z := by
  have rp := zero_lt_one.trans_le p.rp
  have dp := p.dp
  unfold guarantee5 result5
  dsimp only
  split
  · rename_i low
    have q := fallback_5 p low.le
    refine ⟨q.1,q.2.trans ?_⟩
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine ⟨h.1,?_⟩
    have a := (Nat.cast_le (α := K)).mpr h.2
    push_cast at a
    rw [← sub_le_iff_le_add'] at a ⊢
    rw [← mul_sub] at a ⊢
    by_cases pos : 0 ≤ ((answer5 G ⌈D⌉₊ ⌈C⌉₊ z).card:K) - n
    · have u := mul_le_mul (Nat.le_ceil D) (Nat.le_ceil r) rp.le (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right u pos).trans
      exact a.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (sq_nonneg C)) (by positivity))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge pos)) (by positivity)

end Spanning.Regular
