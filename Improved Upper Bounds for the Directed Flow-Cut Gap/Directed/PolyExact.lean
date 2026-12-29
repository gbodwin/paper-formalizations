import Directed.PolyBins
namespace Directed.Poly
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {k n b : ℕ} {x : J → ℚ}

def Whole (q : ℚ) := ∃ a : ℤ, q = (a:ℚ)
def Coeff (b : ℕ) (q : ℚ) := Whole q ∧ |q| ≤ ((2^b:ℕ):ℚ)

theorem integral_dot (a : J → ℚ) (z : J → ℕ) (h : ∀ j, Whole (a j)) :
    Whole (dot a (fun j => z j)) := by
  choose f e using h
  refine ⟨∑ j, f j * z j,?_⟩
  simp only [dot,e,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

theorem strict_zero {q : ℚ} (h : Whole q) (hk : |q*k| < (k:ℚ)) : q = 0 := by
  obtain ⟨m,rfl⟩ := h
  rw [abs_mul,show |(k:ℚ)| = k from abs_of_nonneg (Nat.cast_nonneg k)] at hk
  have a : |(m:ℚ)| < 1 := lt_of_mul_lt_mul_right (by simpa using hk :
    |(m:ℚ)| * k < 1*(k:ℚ)) (Nat.cast_nonneg _)
  have b : |m| < (1:ℤ) := by exact_mod_cast a
  have e : m = 0 := by rw [abs_lt] at b; omega
  simp [e]

theorem integer_lock (k : ℕ) (x : J → ℚ) (z : J → ℕ) (t : ℚ)
    (hz : ∀ j, x j = 0 → z j = 0)
    (he : ∀ j ∈ supp x, |((z j:ℚ) - t*x j)*(k:ℚ)| ≤ 1)
    (hs : (supp x).card ≤ n) (hk : n*2^b < k)
    (a : J → ℚ) (ha : ∀ j, Coeff b (a j)) (hx : dot a x = 0) :
    dot a (fun j => z j) = 0 := by
  let r (j : J) := ((z j:ℚ) - t*x j)*(k:ℚ)
  have eq : dot a (fun j => z j) * k = ∑ j ∈ supp x, a j * r j := by
    rw [sum_subset (subset_univ (supp x)) (by
      intro j _ hj
      have e : x j = 0 := by simpa [supp] using hj
      simp [r,hz j e,e])]
    rw [← sub_zero (dot a (fun j => (z j:ℚ)) * k),← mul_zero (t*(k:ℚ)),← hx]
    simp only [dot,sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold r; ring
  apply strict_zero (k:=k) (integral_dot _ _ (fun j => (ha j).1))
  rw [eq]
  calc
    _ ≤ ∑ j ∈ supp x, |a j * r j| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _j ∈ supp x, ((2^b:ℕ):ℚ) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact (mul_le_mul (ha j).2 (he j hj) (abs_nonneg _) (Nat.cast_nonneg _)).trans (by simp)
    _ < (k:ℚ) := by
      rw [sum_const,nsmul_eq_mul]
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hk

def radius (n b : ℕ) := (b+n)*n
theorem small_ray (hs : (supp x).card ≤ n) (hx : ∀ j, 0 ≤ x j) (pos : ∃ j, 0 < x j)
    (b : ℕ) :
    ∃ z : J → ℕ, (∀ j, z j ≤ 2^radius n b) ∧ (∃ j, z j ≠ 0) ∧
      (∀ j, x j = 0 → z j = 0) ∧
      ∀ a, (∀ j, Coeff b (a j)) → dot a x = 0 → dot a (fun j => z j) = 0 := by
  obtain ⟨j,hj⟩ := pos
  have h : j ∈ supp x := mem_filter.mpr ⟨mem_univ _,hj.ne'⟩
  let k := 2^(b+n)
  have hk : n*2^b < k := by
    unfold k
    rw [pow_add,Nat.mul_comm n]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
  have onS : On (supp x) x := fun i hi => by simpa [supp] using hi
  obtain ⟨z,t,a,p,q,e⟩ := round_ray (Nat.zero_lt_of_lt hk) hs ⟨j,h⟩ hx onS ⟨j,h,hj⟩
  rw [radius,pow_mul]
  exact ⟨z,a,p,q,integer_lock k x z t q e hs hk⟩
end Directed.Poly
