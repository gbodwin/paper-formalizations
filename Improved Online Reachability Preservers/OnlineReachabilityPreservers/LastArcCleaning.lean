import OnlineReachabilityPreservers.LastArcColors

/-! Same-cutoff, output-average cleaning at six. Only triangles whose
second arc is later than each of the other two paths require a color change. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
variable {q : ℕ}

theorem flat_colored (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (pos : 0 < mass rows)
    {color : Fin p → Fin n → Fin q} (ok : Separate rows color) :
    Flat n p 6 (mass rows) (q*(8*512^2)) := by
  obtain ⟨kept,part,none,share⟩ := select_color ss hq ok
  have positive : 0 < mass kept := Nat.pos_of_mul_pos_left (pos.trans_le share)
  have pick : Flat n p 6 (mass kept) (8*512^2) := by
    by_cases long : p ≤ mass kept
    · exact no_rise (fun i => (part i).nodup (ss i))
        (localOrderAdmissible_of_sublist (half := true) ss part free) hp long none
    have few : mass kept ≤ 1 * max n p := by omega
    exact (of_full (Cascade.linear hn hp positive (by decide : 0 < 1) few) positive).weaken
      (by decide)
  obtain ⟨v,hv,s,hs,l,ps,pl,low,witness⟩ := pick
  refine ⟨v,hv,s,hs,l,ps,pl,?_,witness⟩
  rw [mul_assoc]
  exact share.trans (Nat.mul_le_mul_left _ low)

def cost (q : ℕ) := max 2 (q*(8*512^2)) * RowBand.loss 6 1

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (pos : 0 < mass rows)
    {color : Fin p → Fin n → Fin q} (ok : Separate rows color) :
    Clean n p 6 (mass rows) (cost q) := by
  by_cases long : p ≤ mass rows
  · exact (flat_colored ss free hn hp hq pos ok).clean long pos (by decide) (by decide)
  have factor : 0 < cost q := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ cost q * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ factor)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ :=
    Cascade.linear (k:=6) hn hp pos factor pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem literal (valid : LiteralHalf 6 rows)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (dense : n ≤ mass rows)
    {color : Fin p → Fin n → Fin q} (ok : Separate rows color) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*cost q)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=cost q) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp hq (hn.trans_le dense) ok)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.LastArc
