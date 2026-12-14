import OnlineReachabilityPreservers.TangleLoads

/-! Pay for a whole family of simultaneous collision events and clipping
through a single average over assignments of common seeds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle SharedBins
variable {V I Ω T : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {D : ℕ}

theorem overflow (ok : Balanced c u) (i : I) (s : Finset V) (big : 30 ≤ D)
    (fit : s.card ≤ q i*D) :
    10*(∑ f : V → Ω, waste s (c i ∘ f) D) ≤ Fintype.card (V → Ω)*s.card := by
  have pos : 0 < q i := Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := Ω)).trans_eq (ok.size i))
  have total := sum_le_sum (s := univ) fun (f : V → Ω) _ =>
    estimate (s := 5) s (c i ∘ f) pos big fit
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at total
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q i by omega)
  nlinarith only [total,second ok i s]

variable [Fintype T] [Fintype I] (F : T → List (Step I V))

def cost (q : I → ℕ) (N : ℕ) := ∑ t, N / factor q (F t)

theorem mean (ok : Balanced c u) (h : ∀ t, Forest (F t)) (X : I → Finset V)
    (big : 30 ≤ D) (fit : ∀ i, (X i).card ≤ q i*D) :
    ∃ f : V → Ω, 10 * Fintype.card (V → Ω) *
      ((∑ i, waste (X i) (c i ∘ f) D) + ∑ t, event c (F t) f) ≤
      Fintype.card (V → Ω) * (∑ i, (X i).card) + 10 * cost F q (Fintype.card (V → Ω)) := by
  let N := Fintype.card (V → Ω)
  let W (f : V → Ω) := (∑ i, waste (X i) (c i ∘ f) D) + ∑ t, event c (F t) f
  have loss := sum_le_sum (s := univ) fun i _ => overflow ok i (X i) big (fit i)
  rw [← mul_sum,← mul_sum,sum_comm] at loss
  have bad (t : T) : ∑ f, event c (F t) f = N / factor q (F t) := by
    have exactRate := count ok (h t)
    have pos := Nat.pos_of_mul_pos_right ((Fintype.card_pos (α := V → Ω)).trans_eq exactRate.symm)
    unfold N
    rw [← exactRate,Nat.mul_div_cancel_left _ pos]
  have hits : (∑ f, ∑ t, event c (F t) f) = cost F q N := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => bad t
  obtain ⟨f,_,low⟩ := exists_min_image univ W univ_nonempty
  have m := sum_le_sum (s := univ) fun g mg => low g mg
  rw [sum_const,card_univ,smul_eq_mul] at m
  unfold W at m
  rw [sum_add_distrib,hits] at m
  refine ⟨f,?_⟩
  unfold N at m
  nlinarith only [loss,m]

end OnlineReachabilityPreservers.Tangle
