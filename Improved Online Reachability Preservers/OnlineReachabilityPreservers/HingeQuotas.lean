import OnlineReachabilityPreservers.HingePacking
import OnlineReachabilityPreservers.RaffleResidue

/-! Both sides admit a canonical budget of colors. Use enough colors
for all incidences even before either of the two pruning steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle
variable {n M : ℕ}

def quotas (d : Fin n → ℕ) (M : ℕ) (i : Fin n) := 1 + d i / (4*M/n)

theorem room (d : Fin n → ℕ) (dense : 8*n < M) (hn : 0 < n)
    (sum : ∑ i, d i = M) :
    50 * (∑ i, quotas d M i) ≤ 63 * n ∧
    (∀ i, d i ≤ quotas d M i * (4*M/n)) ∧ (∀ i, quotas d M i ≤ n) := by
  let D := 4*M/n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have rem := Nat.mod_lt (4*M) hn
  have eq : 4*M % n + n*D = 4*M := Nat.mod_add_div _ _
  have cap : 50*M ≤ 13*n*D := by rw [mul_assoc];omega
  have le : (∑ i, d i / D)*D ≤ M := by
    rw [sum_mul]
    exact (sum_le_sum fun i _ => Nat.div_mul_le_self (d i) D).trans_eq sum
  have total : 50*(∑ i, d i / D) ≤ 13*n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ le).trans cap
  refine ⟨?_,?_,?_⟩
  · simp only [quotas,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    unfold D at total
    omega
  · intro i
    change d i ≤ (1 + d i/D)*D
    rw [add_mul,one_mul,mul_comm (d i / D)]
    have := Nat.mod_add_div (d i) D
    have := Nat.mod_lt (d i) pos
    omega
  · intro i
    have h := single_le_sum (f := fun l => d l / D) (fun _ _ => Nat.zero_le _) (mem_univ i)
    change 1 + d i / D ≤ n
    omega

theorem refine_dvd {q : Fin n → ℕ} (pos : ∀ i, 0 < q i) :
    Refines (fun i j => q i ∣ q j) (residue (Q := n.factorial) pos) := by
  intro i j d z w h
  have eq : z.val % q j = w.val % q j := congrArg Fin.val h
  apply Fin.ext
  change z.val % q i = w.val % q i
  rw [← Nat.mod_mod_of_dvd z.val d,eq,Nat.mod_mod_of_dvd _ d]

end OnlineReachabilityPreservers.Hinge
