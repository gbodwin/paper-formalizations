import Spanning.RealWhp

namespace Spanning.Price
open Regular Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {I : Input n} {D C r : K} {H : Graph (Vertex n)} {m : Mode}

def Root (m : Mode) (r : K) (n : ℕ) :=
  match m with
  | .three => r^2 = n
  | .five => r^3 = n

def Optimal (G : Graph (Vertex n)) (m : Mode) (C r : K) (H : Graph (Vertex n)) :=
  match m with
  | .three => Spanner G H 3 ∧ (H.card:K) ≤ mult3 n C*n*r
  | .five => Spanner G H 5 ∧ (H.card:K) ≤ n+C*mult5 n C*n*r

theorem reaches (p : Parameters I.graph D C r) (eq : Root m r n)
    (g : Sized I.graph m D C r H) : Optimal I.graph m C r H := by
  have rp := zero_lt_one.trans_le p.rp
  cases m with
  | three =>
    change r^2 = n at eq
    refine ⟨g.1,le_of_mul_le_mul_left (g.2.trans ?_) rp⟩
    change mult3 n C * (n:K)^2 ≤ _
    exact le_of_eq (by rw [← eq]; ring)
  | five =>
    change r^3 = n at eq
    have dp := p.dp
    have cp := zero_lt_one.trans_le p.cp
    have a : 0 ≤ mult5 n C := by unfold mult5; dsimp only; positivity
    refine ⟨g.1,le_of_mul_le_mul_left (g.2.trans ?_) (mul_pos dp rp)⟩
    rw [mul_add]
    apply add_le_add_right
    change mult5 n C * (n:K)^2 ≤ _
    have b := mul_le_mul_of_nonneg_right p.bound
      (show 0 ≤ mult5 n C * n * r^2 by positivity)
    calc
      _ = r * (mult5 n C * n * r^2) := by rw [← eq]; ring
      _ ≤ C*D * (mult5 n C * n * r^2) := b
      _ = _ := by ring

theorem optimal_input (p : Band I.graph D C) (rp : 1 ≤ r) (lt : C*D < r) (m : Mode) :
    Optimal I.graph m C r I.graph := by
  have h := (below p lt).2
  cases m with
  | three =>
    have c : 1 ≤ mult3 n C := by
      apply (one_le_pow₀ p.cp (n := 2)).trans
      unfold mult3
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨spanner_of_edges Subset.rfl (fun _ z => (Short.edge z).relax (by decide)),?_⟩
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) c)
      (zero_le_one.trans rp))
  | five =>
    have c : 1 ≤ mult5 n C := by
      apply (one_le_pow₀ p.cp (n := 2)).trans
      unfold mult5
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨spanner_of_edges Subset.rfl (fun _ z => (Short.edge z).relax (by decide)),?_⟩
    apply h.trans
    apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le p.cp c))
      (zero_le_one.trans rp)

end Spanning.Price
