import ReachabilityPreservers.ShortKernel
namespace ReachabilityPreservers.Short
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def val (a : I → ℤ) (x : I → ℚ) : ℚ := ∑ i, (a i:ℚ) * x i

def Norm (A : J → I → ℤ) (d : I) (x : I → ℚ) :=
  x d = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ j, val (A j) x = 0

omit [Fintype J] in
theorem clear_den {A : J → I → ℤ} {d : I} {x : I → ℚ} (u : Norm A d x) :
    ∃ p, Sol A d p := by
  classical
  let D := ∏ i, (x i).den
  have pos : 0 < D := prod_pos fun i _ => (x i).den_pos
  have dp : (0:ℚ) < D := by exact_mod_cast pos
  have scaled (i) : ∃ n : ℕ, (n:ℚ) = D*x i := by
    obtain ⟨k,h⟩ : (x i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    have e : D*x i = ((k:ℤ)*(x i).num:ℤ) := by
      rw [h]
      push_cast
      rw [mul_comm (↑(x i).den:ℚ),mul_assoc,Rat.den_mul_eq_num]
    have g : 0 ≤ (k:ℤ)*(x i).num := by
      have v := mul_nonneg dp.le (u.2.1 i)
      rw [e] at v
      exact_mod_cast v
    refine ⟨((k:ℤ)*(x i).num).natAbs,?_⟩
    rw [e]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg g)
  choose p q using scaled
  refine ⟨p,?_,fun j => ?_⟩
  · have g : (0:ℚ) < p d := by rw [q,u.1,mul_one];exact dp
    exact_mod_cast g
  · have g : (dot (A j) p:ℚ) = D * val (A j) x := by
      unfold dot val
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [q];ring
    rw [u.2.2,mul_zero] at g
    exact_mod_cast g

def width (n m B : ℕ) := bits (2*(n*B)+1) * m
theorem bound_le (n m B : ℕ) : bound n m B ≤ 2^width n m B := by
  unfold width bound
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _

theorem normalized {A : J → I → ℤ} {d : I} {B : ℕ} (h : ∀ j i, (A j i).natAbs ≤ B)
    (yes : ∃ x, Norm A d x) :
    ∃ p : I → ℕ, 0 < p d ∧ (∀ i, p i ≤ 2^width (Fintype.card I) (Fintype.card J) B) ∧
      Norm A d (fun i => (p i:ℚ)/p d) := by
  obtain ⟨x,a⟩ := yes
  obtain ⟨p,u,w⟩ := small h (clear_den a)
  have g : (0:ℚ) < p d := by exact_mod_cast u.1
  refine ⟨p,u.1,fun i => (w i).trans (bound_le _ _ _),div_self g.ne',
    fun i => div_nonneg (by positivity) g.le,fun j => ?_⟩
  have z : (dot (A j) p:ℚ) = 0 := by rw [u.2];simp
  unfold dot at z
  push_cast at z
  simp only [val,div_eq_mul_inv,← mul_assoc,← sum_mul,z,zero_mul]
end ReachabilityPreservers.Short
