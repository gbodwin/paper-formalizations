import OnlineReachabilityPreservers.LiftedBoxRows
import OnlineReachabilityPreservers.IncreasingFullAverageCleaning
import OnlineReachabilityPreservers.SpanTwelve

/-! At the sixth-power scale replace the selected family by a lattice
with full exclusion at every size. The final caps use its output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset
local notation "Before" => SourceAudit.BeforeIn

def Output (n p k M C : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
    M ≤ C*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean

variable {n p k A B M C : ℕ}

theorem Output.lift (h : Output n p k A C) (upper : A ≤ M) (pay : M ≤ B*A) :
    Output n p k M (B*C) := by
  obtain ⟨v,hv,q,hq,out,nd,ok,keep,cap,caps⟩ := h
  refine ⟨v,hv,q,hq,out,nd,ok,?_,cap.trans upper,caps⟩
  rw [mul_assoc]
  exact pay.trans (Nat.mul_le_mul_left B keep)

theorem Output.weaken (h : Output n p k M C) (le : C ≤ B) : Output n p k M B := by
  obtain ⟨v,hv,q,hq,out,nd,ok,keep,cap,caps⟩ := h
  exact ⟨v,hv,q,hq,out,nd,ok,keep.trans (Nat.mul_le_mul_right _ le),cap,caps⟩

theorem linear (hn : 0 < n) (hp : 0 < p) (pos : 0 < M) (factor : 0 < C)
    (small : M ≤ C*max n p) : Output n p k M C := by
  have bound : M ≤ C * max (min n M) (min p M) := by
    by_cases inside : max n p ≤ M
    · rw [min_eq_left (show n ≤ M by omega),min_eq_left (show p ≤ M by omega)]
      exact small
    rw [show max (min n M) (min p M) = M by omega]
    exact Nat.le_mul_of_pos_left M factor
  obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_of_linear_mass_with_factor (k := k) false
      (lt_min hn pos) (lt_min hp pos) (min_le_right n M) (min_le_right p M) bound
  exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,mass,cap,caps⟩

theorem lattice (hn : 0 < n) (hp : 0 < p) (pos : 0 < A)
    (bound : 72*max n p ≤ A → A^6 ≤ 72^6*(n^4*p^3)) :
    Output n p k A (1152*523) := by
  by_cases small : A ≤ 576*max n p
  · exact linear hn hp pos (by decide) (small.trans (Nat.mul_le_mul_right _ (by decide)))
  let B := A/72
  have largeV : 8*n ≤ B := by unfold B; omega
  have largeP : 8*p ≤ B := by unfold B; omega
  have density : B^6 ≤ 512*(n*p)^3*max n p := by
    have a : B^6 ≤ n^4*p^3 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 72^6)
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left (Nat.mul_div_le A 72) _).trans (bound (by omega))
    exact a.trans (calc
      _ = 1*(n*p)^3*n := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (le_max_left ..))
  obtain ⟨a,ha,b,hb,base,_,valid,free,mass,upper,_⟩ :=
    exists_frozen_full_all_of_symmetric_density hn hp largeV largeP density
  have nd (i) := (valid i).2
  have nonzero : 0 < ∑ i, (base i).length := by omega
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card nd univ).symm ▸ nonzero)
  obtain ⟨v,hv,q,hq,out,simple,ok,share,cap,caps⟩ :=
    regularization_list_output_average_full_all base nd free (Nat.zero_lt_of_lt z.isLt)
      (Nat.zero_lt_of_lt i.isLt) (by omega) (by omega)
  have witness : Output n p k (∑ i, (base i).length) 523 :=
    ⟨v,hv.trans ha,q,hq.trans hb,out,simple,fun j _ => ok j,share,cap,caps⟩
  exact witness.lift (upper.trans (Nat.div_le_self ..)) (by unfold B at mass; omega)

end OnlineReachabilityPreservers.Cascade
