import OnlineReachabilityPreservers.WindowArcFlat

/-! Cleaning at the output averages, including the case of one rank per path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical
variable {Q : Fin p → Finset ℕ} {r B : ℕ}

def windowCost (r B : ℕ) := max 2 (windowLoss r B) * RowBand.loss 6 1

theorem window_indexed (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass src) (check : WindowTest src r B Q) :
    Clean n p 6 (mass src) (windowCost r B) := by
  by_cases long : p ≤ mass src
  · exact (window_flat ss free hp long check).clean long pos (by decide) (by decide)
  have factor : 0 < windowCost r B := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass src ≤ windowCost r B * max n p :=
    (show mass src ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ factor)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ :=
    Cascade.linear (k:=6) hn hp pos factor pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem window_literal (valid : LiteralHalf 6 src)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass src) (check : WindowTest src r B Q) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass src ≤ (18*windowCost r B)*mass out ∧ mass out ≤ mass src ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=windowCost r B) src valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => window_indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense) check)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

/-- A different single rank may be chosen for each row, with no
restriction on intersections between the underlying lists. -/
theorem single_rank (cut : Fin p → ℕ) (W : ℕ) :
    rankCharge src (returning src (fun i => {cut i}) W) (fun i => {cut i}) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun q hit => card_eq_zero.mpr ?_
  apply eq_empty_of_forall_notMem
  intro a m
  obtain ⟨_,_,x,on,_,lt⟩ := mem_filter.mp m
  obtain ⟨_,_,_,_,_,_,_,_,k,kQ,_,hi⟩ := (mem_returning.mp on).2
  have eq : q = k := (mem_singleton.mp hit).trans (mem_singleton.mp kQ).symm
  exact lt.not_ge (eq.le.trans hi)

theorem single_test (cut : Fin p → ℕ)
    (many : mass src ≤ r * mass (returning src (fun i => {cut i}) (mass src/p))) :
    WindowTest src r 0 (fun i => {cut i}) := by
  exact ⟨many,by rw [single_rank,zero_mul]⟩

end OnlineReachabilityPreservers.LastArc
