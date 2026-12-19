import DirectedFlowCutGap.BinaryRandomWord
import DirectedFlowCutGap.EncodedSolverBits

/-! On an independent fair-bit primitive the binary counter loop
produces exactly the literal tape distribution, including the empty
case and noncanonical requests with high zero bits. -/
namespace DirectedFlowCutGap.CompactFairWord
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero isZero_spec)
open BinaryRandomWord (word Output)
open EncodedSolverBits (fairTape)
open FiniteDrawTrees (uniformDraw)

noncomputable def coin : PMF Bool :=
  (uniformDraw 2 (by decide)).map fun i => decide (i.val = 1)

theorem law (c : Bits) :
    (word coin c).map Output.bits = fairTape (value c) := by
  induction c using (measure value).wf.induction with
  | h c ih =>
    rw [word]
    by_cases hz : (isZero c).1 = true
    · have hv := (isZero_spec c).1.mp hz
      simp only [hz,dite_true]
      conv_rhs => rw [hv,fairTape]
      exact PMF.pure_map _ _
    · have pos : 0 < value c :=
        Nat.pos_of_ne_zero fun eq => hz ((isZero_spec c).1.mpr eq)
      have step : value c = value (predecessor c).1 + 1 := by
        rw [(predecessor_spec c).1]
        omega
      have recLaw := ih (predecessor c).1 (show value (predecessor c).1 < value c by omega)
      conv_rhs => rw [step,fairTape,← recLaw]
      simp only [dite_eq_right hz]
      change (PMF.bind coin _).map _ = _
      rw [coin,PMF.bind_map,PMF.map_bind]
      apply congrArg ((uniformDraw 2 (by decide)).bind)
      funext i
      rw [PMF.map_comp]
      change (PMF.bind (word coin (predecessor c).1) _).map _ = _
      rw [PMF.map_bind]
      apply congrArg ((word coin (predecessor c).1).bind)
      funext r
      exact PMF.pure_map _ _

end DirectedFlowCutGap.CompactFairWord
