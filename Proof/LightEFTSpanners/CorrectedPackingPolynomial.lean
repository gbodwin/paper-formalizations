import LightEFTSpanners.CorrectedPaidPacking
import LightEFTSpanners.CorrectedPolynomialComposition

/-! One uniform polynomial covers the measured forest implementation,
including projection and pruning, for all unsaturated inputs. -/
namespace LightEFTSpanners.Pack.Meter
open Raw Raw.Binary
private theorem vertices : BoundedByPoly Size.total Size.n :=
  .base (fun x => by unfold Size.total; omega)
private theorem rows : BoundedByPoly Size.total Size.m :=
  .base (fun x => by unfold Size.total; omega)

set_option maxHeartbeats 3500000 in
theorem packing_slots : BoundedByPoly Size.total (fun x => slotBound x.n (2*x.m) x.n) := by
  unfold slotBound emitFee forestFee pruneFee descentFee layer reductionFee paintSlots rootFee
    splitFee tripleFee allFee pairFee roundSlots exchangeSlots scanSlots tablePass tableSlots
    limit querySlots networkSlots stageSlots pushSlots searchSlots
  dsimp only
  with_reducible
    repeat'
      first
      | exact vertices
      | exact rows
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

theorem arena_poly : BoundedByPoly Size.total (fun x => arena x.n x.m) := by
  unfold arena
  with_reducible
    repeat'
      first
      | exact packing_slots
      | exact vertices
      | exact rows
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

theorem price_poly : BoundedByPoly Size.total (fun x => price x.n x.m) := by
  unfold price heavy move word
  with_reducible
    repeat'
      first
      | exact arena_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow
      | apply BoundedByPoly.log2

theorem uniform_packing :
    ∃ P : Polynomial ℕ, ∀ n (xs : List (Row n)) f k s eps eta,
      budget n xs.length ≤ P.eval (size xs f k s eps eta) := by
  obtain ⟨P,hP⟩ := packing_slots.mul price_poly
  exact ⟨P,fun n xs f k s eps eta => hP ⟨n,xs.length,inputBits xs f k eps eta,s⟩⟩

end LightEFTSpanners.Pack.Meter
