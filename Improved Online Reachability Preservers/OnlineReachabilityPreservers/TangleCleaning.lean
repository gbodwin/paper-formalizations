import OnlineReachabilityPreservers.TangleSplit
import OnlineReachabilityPreservers.RaffleCleaning

/-! A weighted test for preserving the original averages under full exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j : T → I} {x : T → Fin n} {F : T → List (Step I (Fin n))} {R : I → I → Prop}

variable [Fintype T] [Fintype Ω] [Nonempty Ω]

theorem clean (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : 8*p < M)
    (upper : (∑ i, (rows i).length) ≤ M) (ok : Balanced c u)
    (forest : ∀ t, Forest (F t)) (plan : Cover rows k R F j x) (okR : Refines R c)
    (room : 2*(∑ i, q i) ≤ p)
    (pay : 4*Fintype.card (Fin n → Ω)*M + 10*cost F q (Fintype.card (Fin n → Ω)) ≤
      9*Fintype.card (Fin n → Ω)*capacity rows q (4*M/p)) :
    Cascade.Result n p k M := by
  let L := 4*M/p
  have width : 30 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let X i := (rows i).toFinset
  obtain ⟨f,Z,sub,cap,away,share⟩ := Tangle.quota F j x X ok forest width
  let J := Σₗ i, Fin (q i)
  let out := pieces rows Z c f
  have simple (s : J) : (out s).Nodup := List.filter_sublist.nodup (ss s.fst)
  have sizes (s : J) : (out s).length ≤ L :=
    (lengths Z f ss sub c s).trans_le (cap _ _)
  have fit : 2*Fintype.card J ≤ p := by
    simpa only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have total : (∑ s, (out s).length) = ∑ i, (Z i).card := Raffle.count Z f ss sub c
  have le : (∑ s, (out s).length) ≤ M := by
    rw [total]
    exact (sum_le_sum fun i _ => (card_le_card (sub i)).trans_eq
      (List.toFinset_card_of_nodup (ss i))).trans upper
  have paid : 2*M ≤ 5*(∑ s, (out s).length) := by
    rw [total]
    have eq : (∑ i, min (q i*L) (X i).card) = capacity rows q L :=
      sum_congr rfl fun i _ => by simp [X,List.toFinset_card_of_nodup (ss i)]
    rw [eq] at share
    have low : 4*Fintype.card (Fin n → Ω)*M ≤ 10*Fintype.card (Fin n → Ω)*(∑ i, (Z i).card) :=
      Nat.le_of_add_le_add_right (pay.trans share)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*Fintype.card (Fin n → Ω) from
      Nat.mul_pos (by decide) Fintype.card_pos)
    nlinarith only [low]
  obtain ⟨v,hv,t,ht,paths,nd,valid,low,high,caps⟩ :=
    regularization_list_frozen_of_length_capped_half_path_budget (half := false) out simple
      (Tangle.legal Z f ss free plan okR away) (by simp) hn hp dense (by omega) fit sizes le paid
  exact ⟨v,hv,t,ht,paths,nd,valid,low.trans (Nat.mul_le_mul_right _ (by decide)),high,caps⟩

end OnlineReachabilityPreservers.Tangle
