import Spanning.RegularEntries

namespace Spanning.Price
open Regular Prepare Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {G H : Graph (Vertex n)} {D C r : K} {m : Mode}

def Sized (G : Graph (Vertex n)) (m : Mode) (D C r : K) (H : Graph (Vertex n)) :=
  let c := (⌈C⌉₊:K)
  match m with
  | .three => Spanner G H 3 ∧ r*H.card ≤ (C^2+(c*c+426*c*(c+1))*Nat.clog 2 n)*(n:K)^2
  | .five => Spanner G H 5 ∧ D*r*H.card ≤ D*r*n+(C^2+(c+1)*(426*c*Nat.clog 2 n)^2)*(n:K)^2

theorem rounded (p : Parameters G D C r) (h : quality G m ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊ H) :
    Sized G m D C r H := by
  cases m with
  | three =>
    refine ⟨h.1,?_⟩
    have a := (Nat.cast_le (α := K)).mpr h.2
    push_cast at a
    apply (mul_le_mul_of_nonneg_right (Nat.le_ceil r) (Nat.cast_nonneg _)).trans
    exact a.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg C)) (by positivity))
  | five =>
    have rp := zero_lt_one.trans_le p.rp
    have dp := p.dp
    refine ⟨h.1,?_⟩
    have a := (Nat.cast_le (α := K)).mpr h.2
    push_cast at a
    rw [← sub_le_iff_le_add'] at a ⊢
    rw [← mul_sub] at a ⊢
    by_cases pos : 0 ≤ (H.card:K) - n
    · have u := mul_le_mul (Nat.le_ceil D) (Nat.le_ceil r) rp.le (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right u pos).trans
      exact a.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (sq_nonneg C)) (by positivity))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge pos)) (by positivity)

def cutoff (m : Mode) (n : ℕ) (D : K) : Bool :=
  match m with
  | .three => decide (D^2 ≤ n)
  | .five => decide (D^3 < n)

theorem low_size (p : Parameters G D C r) (a : cutoff m n D = true) :
    Sized G m D C r G := by
  cases m with
  | three =>
    have h := fallback_3 p (of_decide_eq_true a)
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))⟩
  | five =>
    have h := fallback_5 p (le_of_lt (of_decide_eq_true a))
    have rp := zero_lt_one.trans_le p.rp
    have dp := p.dp
    refine ⟨h.1,h.2.trans ?_⟩
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end Spanning.Price
