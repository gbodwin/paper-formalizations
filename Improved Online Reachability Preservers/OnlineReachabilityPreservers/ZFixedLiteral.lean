import OnlineReachabilityPreservers.ZFixedResult
import OnlineReachabilityPreservers.RowBandCriterion

/-! A test on just one maximizer suffices. The parameter p need not
be feasible for every n. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Comparison RowBand
variable {k r b C d : ℕ}

theorem literal (budget : 2*r+6 ≤ k) (pos : 0 < r)
    (test : ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → (∃ x : Family n p, LiteralHalf k x) →
      ∃ rows : Family n p, LiteralHalf k rows ∧ HalfMaximum n p k (mass rows) ∧
        Test rows r k b C d) :
    Literal k (18*denom r k b C d) := by
  intro n p hn hp feasible
  obtain ⟨rows,lit,top,pass⟩ := test hn hp feasible
  obtain ⟨M,high,dense,long⟩ := half_exists hp feasible
  obtain ⟨other,ok,rfl⟩ := high.1
  have le := top.2 other ok
  have two : 2 ≤ k := by omega
  have bound := distinctPathCount_le_square rows lit.1 (fun i => (lit.2.1 i).1)
    (fun i => (lit.2.1 i).2) two lit.2.2
  have clean := indexed (fun j => (lit.2.1 j).2) lit.2.2 budget pos hn hp
    (hn.trans_le (dense.trans le)) pass
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,valid,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true)
      two hn hp (dense.trans le) (long.trans le) bound clean
  exact ⟨_,top,v,hv,q,hq,out,⟨inj,fun j => ⟨ne j,nd j⟩,valid⟩,lower,upper,caps⟩

end OnlineReachabilityPreservers.FixedReturn
