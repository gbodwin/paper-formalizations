import DirectedFlowCutGap.CompactFreshBits

/-! Uniform polynomial bound on every recorded work counter in support,
with the binary zero tests, predecessor calls and bit requests included. -/
namespace DirectedFlowCutGap.CompactFreshBudget
open BinaryArithmetic (Bits value)
open BinaryRandomWord (instructionBound)
open CompactFreshBits (Report vertex edge support)
open CompactTapeRequest (request formula)
open CompactTapeBudget (allowance)
open CompactFairWord (coin)
open BinaryBudgetExpression (widthCoefficient)
open Polynomial

noncomputable def overhead : Polynomial ℕ :=
  64*(allowance X+1)*(C (widthCoefficient formula)*(X+1+1)+1)

attribute [local irreducible] formula in
theorem draw (s k : Bits) :
    instructionBound (request s k).1 ≤ overhead.eval (s.length+k.length+value k) := by
  obtain ⟨num,width,_⟩ := CompactTapeRequest.spec s k
  let x := s.length+k.length+value k
  have large : s.length+value k ≤ x := by unfold x; omega
  have wide : s.length+k.length ≤ x := by unfold x; omega
  have le : allowance (s.length+value k) ≤ allowance x := by
    rw [← CompactTapeBudget.eval,← CompactTapeBudget.eval x]
    exact PhysicalIntegerRoundingCost.eval_mono _ large
  change instructionBound _ ≤ overhead.eval x
  simp only [instructionBound,num,overhead,eval_mul,eval_add,eval_one,eval_X,eval_C,eval_ofNat,
    CompactTapeBudget.eval]
  have w : (request s k).1.length ≤ widthCoefficient formula*(x+1+1) := width.trans (by gcongr)
  gcongr

theorem paired : ∃ p : Polynomial ℕ, ∀ (s k : Bits),
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support, r.work ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support, r.work ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,hp⟩ := CompactBinarySolver.polynomial
  refine ⟨p+overhead+8,fun s k => ?_⟩
  simp only [eval_add,eval_ofNat]
  constructor
  · intro n D parsed r mem
    obtain ⟨len,_,fee⟩ := support CompactBinarySolver.vertex s k mem
    exact fee.trans (Nat.add_le_add_right
      (Nat.add_le_add ((hp s k r.tape len).1 D parsed) (draw s k)) 8)
  · intro n D parsed r mem
    obtain ⟨len,_,fee⟩ := support CompactBinarySolver.edge s k mem
    exact fee.trans (Nat.add_le_add_right
      (Nat.add_le_add ((hp s k r.tape len).2 D parsed) (draw s k)) 8)

end DirectedFlowCutGap.CompactFreshBudget
