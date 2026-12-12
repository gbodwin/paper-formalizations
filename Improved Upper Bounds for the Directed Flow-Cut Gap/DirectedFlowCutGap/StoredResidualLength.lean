import DirectedFlowCutGap.StoredResidualWire
import DirectedFlowCutGap.MeasuredAutomaticDraw

/-! Recover a polynomial bound on the number of stored rows from a
comparison sampler. Only its list charge is used. This does not charge
the forward search as if it had an oracle. -/
namespace DirectedFlowCutGap.StoredResidualLength
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut)
open ForwardFactorScan (solve)
open DeferredLiftScan (recover)
open MeasuredAutomaticDraw (chargePolynomial)

theorem charged {n : ℕ} (xs : List (Cut n)) :
    xs.length ≤ (AddressedRationalCycleWire.drawCuts xs []).2 := by
  by_cases pos : 0 < xs.length
  · have lower : xs.length ≤ (MeasuredDefaultFamilySampler.draw xs pos []).2 := by
      simp only [MeasuredDefaultFamilySampler.draw,BinaryFamilySampler.listCharge,List.size_toArray]
      nlinarith
    simp only [AddressedRationalCycleWire.drawCuts,dite_eq_left pos]
    cases (MeasuredDefaultFamilySampler.draw xs pos []).1 <;> dsimp only <;> omega
  · have zero : xs.length = 0 := by omega
    rw [zero]
    exact Nat.zero_le _

theorem projected (source : Bits) :
    (solve source).1.map recover = (MeasuredAutomaticScan.solve source).1 := by
  rw [ForwardFactorScan.solve_eq]
  dsimp only
  rw [(DeferredLiftScan.solve_spec source).1,MeasuredRoundScan.solve_eq,RowPreparedScan.solve_eq]
  exact MeasuredPrunedScan.solve_value source

theorem bounds {source : Bits} {n a : ℕ} {paid : Adjacency n} {xs : List (Cut n)}
    (found : (solve source).1 = some ⟨n,a,paid,xs⟩) :
    n ≤ source.length ∧ xs.length ≤ chargePolynomial.eval source.length := by
  have old : (DeferredLiftScan.solve source).1 = some ⟨n,a,paid,xs⟩ := by
    rw [ForwardFactorScan.solve_eq] at found
    exact found
  refine ⟨(DeferredLiftScan.solve_spec source).2.2 _ old,?_⟩
  have hit := (projected source).symm
  rw [found,Option.map_some] at hit
  have cost := MeasuredAutomaticDraw.draw_paid source []
  simp only [MeasuredAutomaticDraw.draw,hit,recover] at cost
  have lower := charged (DeferredLiftTrial.materialize (paid,xs))
  have len : (DeferredLiftTrial.materialize (paid,xs)).length = xs.length := by simp [DeferredLiftTrial.materialize]
  rw [len] at lower
  exact lower.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans cost))

end DirectedFlowCutGap.StoredResidualLength
