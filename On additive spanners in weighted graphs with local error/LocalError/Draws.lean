import LocalError.OriginalRate

namespace LocalError.Bernoulli
open Finset
variable {Ω : Type} [DecidableEq Ω]

/-- Cost of a sampler stopped at its first accepted draw or at a finite horizon. -/
def draws (S : Finset Ω) : (j : ℕ) → (Fin j → Ω) → ℕ
  | 0, _ => 0
  | j+1, f => 1 + if f 0 ∈ S then 0 else draws S j (Fin.tail f)

theorem expected [Fintype Ω] (S : Finset Ω) (b : ℕ) (hb : Fintype.card Ω ≤ b*S.card)
    (j : ℕ) : ∑ f : Fin j → Ω, draws S j f ≤ b * Fintype.card Ω ^ j := by
  let n := Fintype.card Ω
  induction j with
  | zero => simp [draws]
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j+1) => Ω)
    let F := fun x : Ω × (Fin j → Ω) => 1 + if x.1 ∈ S then 0 else draws S j x.2
    have he : (∑ f, draws S (j+1) f) = ∑ x, F x := by
      refine (Fintype.sum_equiv e F _ ?_).symm
      intro x
      change F x = draws S (j+1) (Fin.cons x.1 x.2)
      simp [draws,F]
    let R := (univ : Finset Ω).filter (fun x => x ∉ S)
    have hr : S.card + R.card = n := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun x => x ∈ S)
      simpa [R,n] using h
    have hf : (∑ x, F x) = n*n^j + R.card * ∑ f, draws S j f := by
      unfold F
      rw [Fintype.sum_prod_type_right]
      simp only [sum_add_distrib,sum_ite,sum_const_zero,zero_add,sum_const,smul_eq_mul,
        card_univ,Fintype.card_fun,Fintype.card_fin,mul_one]
      rw [← mul_sum,mul_comm]
    rw [he,hf,pow_succ']
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left R.card ih) _).trans
    have h : n + R.card*b ≤ b*n := by
      calc
        _ ≤ b*S.card + R.card*b := Nat.add_le_add_right hb _
        _ = b*n := by rw [mul_comm R.card,← mul_add,hr]
    rw [← mul_assoc,← add_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ h

theorem drawBudget (V : Type) [Fintype V] [DecidableEq V] {t : ℕ} (B : Finset (Fin t))
    (ht : 0 < t) (hn : 0 < Fintype.card V) (j : ℕ) :
    (∑ f : Fin j → V → Fin t, draws (pool V B) j f) ≤
      (Fintype.card V*B.card + t) * (t^Fintype.card V)^j := by
  have hc : Fintype.card (V → Fin t) ≤ (Fintype.card V*B.card+t)*(pool V B).card := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply (retry V B ht hn).trans
    apply Nat.mul_le_mul_right
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  simpa [Fintype.card_fun] using expected (pool V B) _ hc j
end LocalError.Bernoulli
