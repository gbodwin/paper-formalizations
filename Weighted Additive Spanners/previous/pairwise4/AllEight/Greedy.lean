import AllEight.Budget
open Finset
namespace WA.Exec.Eight
open Two (chooseRoots choose_spec uncovered hitBy adj stars)
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

def roots (N : Network V) := chooseRoots N (cube n) (vertices V) univ

theorem roots_spec (N : Network V) :
    #(roots N) ≤ (cube n)^2 ∧ #(Two.stars N (roots N)) ≤ n * cube n := by
  let U := uncovered N univ (roots N)
  obtain ⟨bound,left⟩ := choose_spec N (cube n) (vertices V) univ
  rw [card_univ] at bound
  constructor
  · by_cases h : 0 < cube n
    · exact Nat.le_of_mul_le_mul_left (bound.trans ((cube_bounds n).1.trans (pow_succ' (cube n) 2).le)) h
    have le := (cube_bounds n).1
    have := card_le_univ (roots N)
    rw [show cube n = 0 by omega] at le
    simp at le
    omega
  have eq : ∑ x ∈ U, #(adj N x) = ∑ r : V, #(hitBy N U r) := by
    calc
      _ = ∑ x ∈ U, ∑ r : V, if r ∈ adj N x then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter]
        simp [hitBy]
  have sz : #(Two.stars N (roots N)) ≤ ∑ x ∈ U, #(adj N x) :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  apply sz.trans
  rw [eq]
  simpa [U,roots] using sum_le_sum (s := (univ : Finset V))
    (fun r _ => left r (by simp [vertices]))

theorem greedy_size (N : Network V) : #(trial N (roots N)) ≤ 9*n*cube n := by
  obtain ⟨small,sz⟩ := roots_spec N
  have s : #((Exec.solve N (roots N)).graph) ≤ 7*n*cube n := by
    have h := (charge_size N (roots N)).trans (Nat.mul_le_mul_left _ small)
    rw [← mul_pow] at h
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have le : n ≤ n*cube n := by
    by_cases hn : 0 < n
    · exact Nat.le_mul_of_pos_right _ (cube_pos hn)
    simp [Nat.eq_zero_of_not_pos hn]
  apply (split_size N (roots N)).trans
  apply (Nat.add_le_add (Nat.add_le_add sz le) s).trans
  apply le_of_eq
  ring

end WA.Exec.Eight
