import AllFour.Residual
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

def choose (P : Finset (V × V)) (a b : ℕ) (T : V × V → Finset V) :=
  Pair.cover T (b*a) #P (vertices V) P

def missed (P : Finset (V × V)) (a b : ℕ) (T : V × V → Finset V) :=
  P.filter fun p => n ≤ a*#(T p) ∧ Disjoint (choose P a b T) (T p)

theorem choose_spec (hn : 0 < n) (pos : 0 < #P) (a b : ℕ) (T : V × V → Finset V) :
    #(choose P a b T) ≤ b*a ∧ b*#(missed P a b T) ≤ #P := by
  let U := missed P a b T
  obtain ⟨bound,left⟩ := Pair.cover_spec T (b*a) #P (vertices V) P
  rw [mul_comm #P] at bound
  refine ⟨Nat.le_of_mul_le_mul_right bound pos,?_⟩
  have bad (p) (hp : p ∈ U) := (mem_filter.mp hp).2
  have le : ∀ x, b*a*#(Pair.hits T U x) ≤ #P :=
    fun x => left U (filter_subset ..) (fun p h => (bad p h).2) x (by simp [vertices])
  have eq : ∑ p ∈ U, #(T p) = ∑ x : V, #(Pair.hits T U x) := by
    calc
      _ = ∑ p ∈ U, ∑ x : V, if x ∈ T p then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp [Pair.hits]
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = b * ∑ _p ∈ U, n := by simp [U]; ring
    _ ≤ b * ∑ p ∈ U, a*#(T p) := Nat.mul_le_mul_left _
      (sum_le_sum (fun p h => (bad p h).1))
    _ = ∑ x : V, b*a*#(Pair.hits T U x) := by rw [← mul_sum,eq,← mul_sum]; ring
    _ ≤ n*#P := by simpa using sum_le_sum (s := (univ : Finset V)) (fun x _ => le x)

end WA.Exec.Four
