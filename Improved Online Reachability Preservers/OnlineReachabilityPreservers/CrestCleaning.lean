import OnlineReachabilityPreservers.CrestDistance

/-! Two deletion tests with a common extraction cost. The distance
test recomputes blocks. The local exclusion game fixes the grid. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k R h m r b : ℕ} {rows : Family n p}

def Witness (rows : Family n p) (k R : ℕ) :=
  (∃ r h m, 0 < h ∧ R = budget r h m ∧ ¬ Persistent rows k r h m) ∨
  (∃ r b, 0 < b ∧ R = bandsCost k b r ∧ ¬ Cove.Persistent rows k b r)

def price (k R : ℕ) := max 2 (fee R) * RowBand.loss k 1

theorem reduce (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ mass rows) (test : Witness rows k R) :
    Flat n p k (mass rows) (fee R) := by
  rcases test with ⟨r,h,m,ph,rfl,miss⟩ | ⟨r,b,pb,rfl,miss⟩
  · exact Classical.byContradiction fun bad => miss (persistence ss ok lo ph hp long bad)
  exact distance ss ok lo hp long pb miss

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8)
    (pos : 0 < mass rows) (test : p ≤ mass rows → Witness rows k R) :
    Clean n p k (mass rows) (price k R) := by
  by_cases long : p ≤ mass rows
  · exact (reduce ss free lo hp long (test long)).clean long pos lo hi
  have big : 0 < price k R := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ price k R * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=k) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem literal (valid : LiteralHalf k rows)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8)
    (dense : n ≤ mass rows) (test : Witness rows k R) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf k out ∧
      mass rows ≤ (18*price k R)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price k R) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by omega) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp lo hi
        (hn.trans_le dense) (fun _ => test))
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Crest
