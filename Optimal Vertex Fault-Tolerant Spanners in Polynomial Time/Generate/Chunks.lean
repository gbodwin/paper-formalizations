import Generate.PrimePower
import Generate.Training
namespace PolynomialVFT.Generate.Field
open Finset

/-- Per-call digit operations, quotient and remainder operations, and
one charge per bilinear term. Includes preparation of the point. -/
def terms (r d : ℕ) :=
  (d+2)*((List.range r).map (· + 1)).sum + (2*d+1) +
    d * (∑ _i : Fin r, (2 + ∑ _j : Fin r, ∑ _k : Fin r, (1 : ℕ)))

theorem cubic (r d : ℕ) (hr : 0 < r) : terms r d ≤ 6*(d+2)*r^3 := by
  unfold terms
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have h1 : 1 ≤ r^3 := Nat.one_le_pow _ _ hr
  have h2 : r^2 ≤ r^3 := Nat.pow_le_pow_right hr (by decide)
  have h3 : r ≤ r^3 := by simpa using Nat.pow_le_pow_right hr (by decide : 1 ≤ 3)
  nlinarith only [h1,Nat.mul_le_mul_left d h1,Nat.mul_le_mul_left d h3,
    Nat.mul_le_mul_left (d+2) ((digit_work r).trans h2)]

theorem interim {p r : ℕ} (a b c : Vector ℕ r) (T : Tensor r) (k : Fin r)
    (ha : ∀ i : Fin r, a[i.val] < p) (hb : ∀ i : Fin r, b[i.val] < p)
    (hc : c[k.val] < p) (ht : ∀ i j : Fin r, T[i.val][j.val][k.val] < p) :
    c[k.val] + ∑ i : Fin r, ∑ j : Fin r, a[i.val]*b[j.val]*T[i.val][j.val][k.val] <
      p + r^2*p^3 := by
  apply Nat.add_lt_add_of_lt_of_le hc
  calc
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, p^3 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (ha i).le (hb j).le) (ht i j).le
    _ = _ := by simp [pow_two,mul_assoc]

theorem binary {r c : ℕ} (hr : 0 < r) (hc : 1 < c)
    {V : Type} [Fintype V] (rank : V ≃ Fin (Fintype.card V))
    (hn : Fintype.card V = 2^(r*c)) :
    ∃ T : Tensor r, Exact rank 2 T (c-1) ∧ terms r (c-1) ≤ 6*(c+1)*r^3 := by
  rw [pow_mul] at hn
  have hq : 1 < 2^r := one_lt_pow₀ (by decide) hr.ne'
  have h : 2^r < Fintype.card V := by
    rw [hn]
    simpa using Nat.pow_lt_pow_right hq hc
  obtain ⟨T,ht⟩ := prime_power rank hr h
  have he : Nat.clog (2^r) (Fintype.card V) = c := by rw [hn,Nat.clog_pow _ _ hq]
  rw [he] at ht
  exact ⟨T,ht,by simpa only [show c-1+2 = c+1 by omega] using cubic r (c-1) hr⟩

/-- In one chunk all original seeds give one map. Its fibers are singletons. -/
theorem diagonal (K : Type) [Field K] [Fintype K] :
    (∀ a : K, ∀ x : (Fin 0 → K) × K, fieldHash a x = x.2) ∧
    (∀ x y : (Fin 0 → K) × K, x ≠ y → x.2 ≠ y.2) ∧
    (∀ b : K, count (fun x : (Fin 0 → K) × K => x.2 = b) = 1) := by
  refine ⟨fun _ _ => by simp [fieldHash,message],fun _ _ he e =>
    he (Prod.ext (Subsingleton.elim _ _) e),?_⟩
  intro b
  simpa only [show (fun x : (Fin 0 → K) × K => fieldHash 0 x = b) = (fun x => x.2 = b)
    by simp [fieldHash,message],pow_zero] using (theorem52 K 0).2 0 b

end PolynomialVFT.Generate.Field
