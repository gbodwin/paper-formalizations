import Bernoulli
namespace MLWAS.Continuous.Original.Draw
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : MLWAS.Graph V} {H : Edges V}
  {x y : V} {r : ℕ} {P : Finset (V × V)} {q : ℝ}

def failed (G : MLWAS.Graph V) (H : Edges V) (x y : V) (T : Finset V) : ℝ :=
  if ¬SampleHit G H T x y then 1 else 0

theorem pair_prob (l : 0 ≤ q) (h : q ≤ 1) (hr : (r:ℝ) ≤ 8*q*Fintype.card V)
    (n : 0 < Fintype.card V) (ok : Coin.Ready G H r x y) :
    (∑ T ∈ (univ : Finset V).powerset, law (amp q) T * failed G H x y T) ≤ 1/64 := by
  rcases ok with o|⟨A,B,sz,bs,j⟩
  · simp [failed,o]
  have avoid : ∀ A : Finset V, Coin.large r A → (1-amp q)^A.card ≤ 1/128 := by
    intro A ha
    have b : (Fintype.card V:ℝ) ≤ (r:ℝ)*A.card := by exact_mod_cast ha.2
    apply tail l h
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr n)
    rw [mul_one]
    exact b.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring))
  have hit : ∀ T : Finset V, failed G H x y T ≤
      (if Disjoint T A then (1:ℝ) else 0) + (if Disjoint T B then 1 else 0) := by
    intro T
    unfold failed
    split_ifs <;> norm_num1
    rename_i no na nb
    exact (no (j T na nb)).elim
  obtain ⟨p,t,_⟩ := amp_bounds l h
  apply le_trans (sum_le_sum (s:=(univ : Finset V).powerset)
    fun T _ => mul_le_mul_of_nonneg_left (hit T) (positive p t T))
  simp_rw [mul_add,sum_add_distrib,miss]
  linarith [avoid A sz,avoid B bs]

theorem expected_rem (l : 0 ≤ q) (h : q ≤ 1) (hr : (r:ℝ) ≤ 8*q*Fintype.card V)
    (n : 0 < Fintype.card V) (ok : ∀ e ∈ P, Coin.Ready G H r e.1 e.2) :
    (∑ T ∈ (univ : Finset V).powerset, law (amp q) T * (Coin.remainder G H P T).card) ≤
      P.card * (1/64:ℝ) := by
  have cnt : ∀ T, ((Coin.remainder G H P T).card:ℝ) =
      ∑ e ∈ P, failed G H e.1 e.2 T := by
    intro T; unfold failed; rw [sum_boole]; rfl
  simp_rw [cnt,mul_sum]
  rw [sum_comm,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  exact fun e he => pair_prob l h hr n (ok e he)

end
end MLWAS.Continuous.Original.Draw
