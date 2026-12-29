import Spanning.RegularRates

namespace Spanning.Price
open Regular Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {D C r : K} {m : Mode} {G H : Graph (Vertex n)}

def baseSize (m : Mode) (n : ℕ) (D r : K) :=
  match m with
  | .three => (n:K)^2/r
  | .five => n+(n:K)^2/(D*r)

def distanceFactor : Mode → ℕ
  | .three => 3
  | .five => 5

theorem size_factor (p : Parameters G D C r) (h : Sized G m D C r H) :
    Spanner G H (distanceFactor m) ∧
    (H.card:K) ≤ (edgeFactor m ⌈C⌉₊ n : K) * baseSize m n D r := by
  obtain ⟨a,b⟩ := mult_bound n p.cp
  have rp := zero_lt_one.trans_le p.rp
  cases m with
  | three =>
    refine ⟨h.1,?_⟩
    rw [baseSize,edgeFactor,← mul_div_assoc,le_div_iff₀ rp,mul_comm]
    exact h.2.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))
  | five =>
    refine ⟨h.1,?_⟩
    have u : 1 ≤ (factor5 ⌈C⌉₊ n:K) :=
      (one_le_pow₀ p.cp (n := 2)).trans
        ((show C^2 ≤ mult5 n C by
          unfold mult5
          dsimp only
          exact le_add_of_nonneg_right (by positivity)).trans b)
    rw [baseSize,edgeFactor,mul_add,← mul_div_assoc]
    apply le_trans _ (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg n) u) le_rfl)
    rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos p.dp rp),mul_comm,mul_sub,sub_le_iff_le_add']
    exact h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right b (sq_nonneg _)))

theorem root_factor (p : Band G D C) (rp : 1 ≤ r) (h : Optimal G m C r H) :
    Spanner G H (distanceFactor m) ∧
    (H.card:K) ≤ (rootFactor m ⌈C⌉₊ n:K) * (n*r) := by
  obtain ⟨a,b⟩ := mult_bound n p.cp
  have hr := zero_lt_one.trans_le rp
  have cp := zero_lt_one.trans_le p.cp
  cases m with
  | three =>
    refine ⟨h.1,h.2.trans ?_⟩
    rw [rootFactor,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) hr.le
  | five =>
    refine ⟨h.1,h.2.trans ?_⟩
    rw [rootFactor,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,one_mul,← mul_assoc _ (n:K) r]
    have pos : 0 ≤ mult5 n C := by unfold mult5; dsimp only; positivity
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) rp)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.le_ceil C) b pos (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hr.le)

end Spanning.Price
