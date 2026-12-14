import OnlineReachabilityPreservers.OrbitThin
import OnlineReachabilityPreservers.OrbitDensity
import OnlineReachabilityPreservers.CascadeLattice

/-! A linear allowance in each of the two original censuses suffices
for all four bounds at the output averages at every half cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset SharedBins Tangle Hinge RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D : ℕ} [NeZero D] {rows : Fin p → List (Fin n)}

def price (D : ℕ) := max 8 (OrderedExpansion.densityLoss (40*D))

def Fits (rows : Fin p → List (Fin n)) (k D : ℕ) :=
  800 * vertexCost rows k ≤ D*seeds p n*mass rows ∧
  800 * pathCost rows k ≤ D*seeds n p*mass rows

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (test : 8*max n p < mass rows → Fits rows k D) :
    Clean n p k (mass rows) (price D) := by
  rcases le_or_gt (mass rows) (8*max n p) with small|large
  · have pay : mass rows ≤ price D * max n p :=
      small.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ :=
      Cascade.linear (k:=k) hn hp pos (by exact lt_of_lt_of_le (by decide : 0 < 8) (le_max_left _ _)) pay
    exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩
  obtain ⟨a,b⟩ := test large
  obtain ⟨U,under,enough,cut⟩ := thin ss free hn hp (by omega) (by omega) a b
  obtain ⟨v,hv,l,hl,out,nd,ok,low,high,caps⟩ := density pos enough under cut
  exact ⟨v,hv,l,hl,out,nd,ok,low.trans (Nat.mul_le_mul_right _ (le_max_right ..)),high,caps⟩

theorem census (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (v : 800 * vertexCost rows k ≤ D*seeds p n*mass rows)
    (w : 800 * pathCost rows k ≤ D*seeds n p*mass rows) :
    Clean n p k (mass rows) (price D) :=
  indexed ss free hn hp pos (fun _ => ⟨v,w⟩)

theorem necessary (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (bad : ¬ Clean n p k (mass rows) (price D)) :
    8*max n p < mass rows ∧ (D*seeds p n*mass rows < 800*vertexCost rows k ∨
       D*seeds n p*mass rows < 800*pathCost rows k) := by
  have fail : ¬ (8*max n p < mass rows → Fits rows k D) :=
    fun h => bad (indexed ss free hn hp pos h)
  unfold Fits at fail
  push Not at fail
  exact ⟨fail.1,or_iff_not_imp_left.mpr (fun h => fail.2 (not_lt.mp h))⟩

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : 8*max n p < mass rows → Fits rows k D) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      mass rows ≤ (18*price D)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention
    (half:=true) (retention:=price D) rows distinct ne ss free two hn hp dense
    (fun _ => indexed ss free hn hp (hn.trans_le dense) test)

end OnlineReachabilityPreservers.Orbit
