import Spanning.DriftRounds

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ}

theorem mass_cap (I : Input n) (r : ℕ) :
    mass I.graph r ≤ (pool I.graph r).card*n + 2*total I r := by
  have a := sum_le_sum (s := pool I.graph r) fun x _ => cap I.graph (unionRows x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at a
  exact a

theorem mass_triv (G : Graph (Vertex n)) (r : ℕ) :
    mass G r ≤ (pool G r).card*n^2 := by
  rw [← Nat.cast_id (pool G r).card,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  unfold pot weight
  have a : ∀ v : Vertex n, (nb G v).card ≤ n :=
    fun v => by simpa [Vertex] using card_le_univ (nb G v)
  apply (sum_le_sum_of_subset (subset_univ _)).trans
  apply (sum_le_sum fun i _ => a i).trans
  simp [Vertex,pow_two]

theorem iter (I : Input n) (j : ℕ) :
    2^j * mass I.graph (4*j) ≤ (pool I.graph (4*j)).card * (2^j * (2*n) + n^2) := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,mul_zero]
    exact (mass_triv I.graph 0).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (pool_live I.graph (4*j)))
    linarith only [Nat.mul_le_mul_left (2^j) (gain I (4*j) 4),
      Nat.mul_le_mul_left ((2^j*2)*(pool I.graph (4*j)).card) (mass_cap I (4*j+4)),
      Nat.mul_le_mul_left (pool I.graph (4*j+4)).card ih]

theorem burn (I : Input n) (j : ℕ) (a : n ≤ 2^j) :
    mass I.graph (4*j) ≤ (pool I.graph (4*j)).card * (3*n) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  linarith only [iter I j,Nat.mul_le_mul_left ((pool I.graph (4*j)).card*n) a]

theorem holm_bound : Holm 8 6 := by
  intro n I d _ _ cut
  let j := Nat.clog 2 n
  let t := d-4*j
  have e : 4*j + t = d := by unfold t j; omega
  have k : d ≤ 2*t := by unfold t j; omega
  have a := gain I (4*j) t
  rw [e] at a
  have b := burn I j (Nat.le_pow_clog (by decide) _)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (pool_live I.graph (4*j)))
  linarith only [a,Nat.mul_le_mul_left (pool I.graph d).card b,
    Nat.mul_le_mul_left ((pool I.graph (4*j)).card*total I d) k]

theorem citation26 : Citation26 := ⟨8,6,by decide,by decide,holm_bound⟩

end Spanning.Out.Drift
