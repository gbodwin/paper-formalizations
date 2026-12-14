import OnlineReachabilityPreservers.DappleRestriction
import OnlineReachabilityPreservers.TangleCleaning
import OnlineReachabilityPreservers.RowBandCleaning

/-! Retain short paths in the original order after one color restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M D : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j : T → I} {x : T → Fin n} {F : T → List (Step I (Fin n))} {R : I → I → Prop}

variable [Fintype T] [Fintype Ω] [Nonempty Ω]

theorem pack (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hp : 0 < p) (long : 8*p < M)
    (upper : (∑ i, (rows i).length) ≤ M) (ok : Balanced c u)
    (forest : ∀ t, Forest (F t)) (plan : Cover rows k R F j x) (okR : Refines R c)
    (room : (∑ i, q i) ≤ p)
    (pay : 4*Fintype.card (Fin n → Ω)*M + 10*D*Tangle.cost F q (Fintype.card (Fin n → Ω)) ≤
      9*D*Fintype.card (Fin n → Ω)*capacity rows q (4*M/p)) :
    RowBand.Short n p k M (3*D) (12*D) := by
  let L := 4*M/p
  have width : 30 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let X i := (rows i).toFinset
  obtain ⟨f,Z,sub,cap,away,share⟩ := Tangle.quota F j x X ok forest width
  let J := Σₗ i, Fin (q i)
  let out := pieces rows Z c f
  have simple (s : J) : (out s).Nodup := List.filter_sublist.nodup (ss s.fst)
  have sizes (s : J) : (out s).length ≤ L :=
    (lengths Z f ss sub c s).trans_le (cap _ _)
  have fit : Fintype.card J ≤ p := by
    simpa only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have total : (∑ s, (out s).length) = ∑ i, (Z i).card := Raffle.count Z f ss sub c
  have le : (∑ s, (out s).length) ≤ M := by
    rw [total]
    exact (sum_le_sum fun i _ => (card_le_card (sub i)).trans_eq
      (List.toFinset_card_of_nodup (ss i))).trans upper
  have low : M ≤ 3*D*∑ s, (out s).length := by
    rw [total]
    have eq : (∑ i, min (q i*L) (X i).card) = capacity rows q L :=
      sum_congr rfl fun i _ => by simp [X,List.toFinset_card_of_nodup (ss i)]
    rw [eq] at share
    let N := Fintype.card (Fin n → Ω)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*N by have : 0 < N := Fintype.card_pos; omega)
    unfold N
    have extra := Nat.zero_le (D*Fintype.card (Fin n → Ω)*(∑ i, (Z i).card))
    nlinarith only [pay,Nat.mul_le_mul_left D share,extra]
  let e := Fintype.orderIsoFinOfCardEq J rfl
  have cnt := e.toEquiv.sum_comp (fun s => (out s).length)
  refine ⟨n,le_rfl,_,fit,out ∘ e,fun i => simple (e i),?_,?_,?_,?_⟩
  · intro r len br before
    apply Dapple.legal Z f ss free plan okR away len
      (br.mapPaths e e.injective (fun _ _ _ h => h))
    exact e.strictMono before
  · simpa only [Function.comp_apply,show ∑ i, (out (e i)).length = _ from cnt] using low
  · exact cnt.trans_le le
  intro i
  change Fintype.card J * (out (e i)).length ≤ 12*D*∑ j, (out (e j)).length
  rw [show ∑ i, (out (e i)).length = _ from cnt]
  have bound : p * L ≤ 4*M := Nat.mul_div_le _ _
  exact (Nat.mul_le_mul fit (sizes (e i))).trans (bound.trans (by nlinarith only [low]))

end OnlineReachabilityPreservers.Dapple
