import Spanning.RegularRoots

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

open Classical in
theorem cor_three_size (s : Simple G) (hn : 2 ≤ n)
    (p : Band G D C) (rp : 1 ≤ r) (sq : r^2 = n) :
    let E := options G D C r
    E.Nonempty ∧ n^22*(E.filter fun z => ¬(Spanner G (result3 G D C z) 3 ∧
      (result3 G D C z).card ≤ mult3 n C*n*r)).card ≤ E.card := by
  classical
  unfold options
  by_cases le : r ≤ C*D
  · rw [ite_eq_left le]
    obtain ⟨live,w⟩ := regular_three_whp s hn (applicable p rp le)
    refine ⟨live,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) w⟩
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a,fun g => b ⟨g.1,root_three rp sq g⟩⟩
  · rw [ite_eq_right le]
    obtain ⟨d,h⟩ := below p (lt_of_not_ge le)
    have lo := (pow_le_pow_left₀ p.dp d.le 2).trans sq.le
    have c : 1 ≤ mult3 n C := by
      apply (one_le_pow₀ p.cp (n := 2)).trans
      unfold mult3
      exact le_add_of_nonneg_right (by positivity)
    have b : (G.card : K) ≤ mult3 n C*n*r :=
      h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) c)
        (zero_le_one.trans rp))
    have id : Spanner G G 3 := spanner_of_edges Subset.rfl
      (fun _ z => (Short.edge z).relax (by decide))
    simp [result3,lo,id,b]

open Classical in
theorem cor_five_size (s : Simple G) (hn : 2 ≤ n)
    (p : Band G D C) (rp : 1 ≤ r) (cb : r^3 = n) :
    let E := options G D C r
    E.Nonempty ∧ n^22*(E.filter fun z => ¬(Spanner G (result5 G D C z) 5 ∧
      (result5 G D C z).card ≤ n + C*mult5 n C*n*r)).card ≤ E.card := by
  classical
  unfold options
  by_cases le : r ≤ C*D
  · rw [ite_eq_left le]
    have valid := applicable p rp le
    obtain ⟨live,w⟩ := regular_five_whp s hn valid
    refine ⟨live,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) w⟩
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a,fun g => b ⟨g.1,root_five valid cb g⟩⟩
  · rw [ite_eq_right le]
    obtain ⟨d,h⟩ := below p (lt_of_not_ge le)
    have lo : D^3 < n := (pow_lt_pow_left₀ d p.dp (by decide : 3 ≠ 0)).trans_eq cb
    have c : 1 ≤ mult5 n C := by
      apply (one_le_pow₀ p.cp (n := 2)).trans
      unfold mult5
      exact le_add_of_nonneg_right (by positivity)
    have b : (G.card : K) ≤ n + C*mult5 n C*n*r :=
      h.trans ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (one_le_mul_of_one_le_of_one_le p.cp c)) (zero_le_one.trans rp)).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have id : Spanner G G 5 := spanner_of_edges Subset.rfl
      (fun _ z => (Short.edge z).relax (by decide))
    simp [result5,lo,id,b]

end Spanning.Regular
