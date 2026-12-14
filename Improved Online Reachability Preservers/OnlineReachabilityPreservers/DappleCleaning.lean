import OnlineReachabilityPreservers.DappleOutput
import OnlineReachabilityPreservers.CascadeLattice

/-! A criterion with any fixed linear constant for half cutoffs six to eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle SharedBins RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} [NeZero D] {rows : Fin p → List (Fin n)}

def price (k D : ℕ) := max 8 (3*D * RowBand.loss k (12*D))

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (lo : 6 ≤ k) (hi : k ≤ 8)
    (test : 8*max n p < mass rows → Fits rows k D) :
    RowBand.Clean n p k (mass rows) (price k D) := by
  rcases le_or_gt (mass rows) (8*max n p) with small|large
  · have pay := small.trans (Nat.mul_le_mul_right (max n p) (le_max_left 8 (3*D * RowBand.loss k (12*D))))
    obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ :=
      Cascade.linear (k:=k) hn hp pos (by exact lt_of_lt_of_le (by decide : 0 < 8) (le_max_left _ _)) pay
    exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ :=
    (Dapple.short ss free hp (by omega) (test large)).clean pos lo hi
  exact ⟨v,hv,l,hl,out,nd,allowed,low.trans (Nat.mul_le_mul_right _ (le_max_right ..)),high,caps⟩

theorem census (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (lo : 6 ≤ k) (hi : k ≤ 8)
    (bound : 20*Tangle.total rows k ≤ D*seeds n p*mass rows) :
    RowBand.Clean n p k (mass rows) (price k D) :=
  Dapple.indexed ss free hn hp pos lo hi (fun _ => fits bound)

theorem necessary (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (lo : 6 ≤ k) (hi : k ≤ 8)
    (bad : ¬ RowBand.Clean n p k (mass rows) (price k D)) :
    8*max n p < mass rows ∧ ¬ Fits rows k D ∧ D*seeds n p*mass rows < 20*Tangle.total rows k := by
  have fail : ¬ (8*max n p < mass rows → Fits rows k D) :=
    fun h => bad (Dapple.indexed ss free hn hp pos lo hi h)
  push Not at fail
  exact ⟨fail.1,fail.2,lt_of_not_ge (fun h => fail.2 (fits h))⟩

theorem literal (distinct : Function.Injective rows) (nonempty : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (lo : 6 ≤ k) (hi : k ≤ 8)
    (test : 8*max n p < mass rows → Fits rows k D) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      mass rows ≤ (18*price k D)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention
    (half:=true) (retention:=price k D) rows distinct nonempty ss free (by omega) hn hp dense
    (fun _ => Dapple.indexed ss free hn hp (hn.trans_le dense) lo hi test)

end OnlineReachabilityPreservers.Dapple
