import OnlineReachabilityPreservers.CovePeel
import OnlineReachabilityPreservers.RowBandBoundary

/-! Cleaning at the output averages when any restriction loses
enough mass in a bounded number of rounds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
def Persistent (rows : Family n p) (k b r : ℕ) :=
  ∀ src : Family n p, (∀ i, (src i).Sublist (rows i)) → ∀ d : ℕ, 0 < d →
    r * mass src < r * mass (peel src (mass rows/p) k b d) + d * mass rows

theorem reduce (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ mass rows) (pb : 0 < b)
    (test : ¬ Persistent rows k b r) : Flat n p k (mass rows) (fee k b r) := by
  by_contra fail
  exact test fun _ sub _ pd => persistence ss ok lo hp long pb fail sub pd

def price (k b r : ℕ) := max 2 (fee k b r) * RowBand.loss k 1

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b)
    (pos : 0 < mass rows) (test : p ≤ mass rows → ¬ Persistent rows k b r) :
    Clean n p k (mass rows) (price k b r) := by
  by_cases long : p ≤ mass rows
  · exact (reduce ss free lo hp long pb (test long)).clean long pos lo hi
  have big : 0 < price k b r := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ price k b r * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=k) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem literal (valid : LiteralHalf k rows)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8) (pb : 0 < b)
    (dense : n ≤ mass rows) (test : ¬ Persistent rows k b r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf k out ∧
      mass rows ≤ (18*price k b r)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price k b r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by omega) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp lo hi pb
        (hn.trans_le dense) (fun _ => test))
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Cove
