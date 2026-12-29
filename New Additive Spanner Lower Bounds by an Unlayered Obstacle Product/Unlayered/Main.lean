import Unlayered.RealStretch
import Unlayered.OwnMoves
import Unlayered.InnerCounts
import Unlayered.WalkProgram
namespace Unlayered
open Grid SimpleGraph Finset

/-- A precise existence statement for the informal Lemma 1. Arbitrarily
large grid products support the pricing and move arguments and force
large additive error at the given linear budget. -/
theorem lemma1 (b N : ℕ) :
    ∃ (C : Product.Config) (d : ℕ), N ≤ d ∧ N ≤ Fintype.card C.Node ∧
      256*b < C.inner.card ∧ 0 < C.m ∧ C.Properties ∧
      (∀ a : C.Demand, C.Own a (C.path a) ∧ Nonempty (C.MoveCosts a d)) ∧
      ∀ H ≤ C.product, (edges H).card ≤ b*Fintype.card C.Node →
        ∃ p ∈ C.demands, C.product.Reachable p.1 p.2 ∧
          C.product.edist p.1 p.2 + d ≤ H.edist p.1 p.2 := by
  obtain ⟨P,R,hc,hd⟩ := Round.parameters (b+1) (by omega) N
  let n := 4*R.d*R.ro
  have hn : 4*R.ro ≤ n := Nat.mul_le_mul_right R.ro (Nat.le_mul_of_pos_right _ R.dp)
  have hp : R.d ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_mul_of_pos_right _ R.rp)
  have he : 256*b < P.c := by omega
  refine ⟨R.config hn,R.d,hd,?_,?_,R.positive hn,R.properties hn,
    fun a => ⟨R.own hn a,⟨R.costs hn a⟩⟩,R.gap hn he le_rfl⟩
  · exact (hd.trans hp).trans ((Nat.le_mul_of_pos_right n (R.dp.trans_le hp)).trans
      (R.node_bounds hn).1)
  · change 256*b < (InnerGrid.W P.c).card
    rwa [InnerGrid.card]
end Unlayered
