import DirectedFlowCutGap.CompactCopiedIO
import DirectedFlowCutGap.CompactTapeRequest
import DirectedFlowCutGap.BinaryNaturalView

/-! Two-stage interface. Ask for a tape with the binary request, then
supply the bits. The ledger counts a binary request, an external allowance of
one unit per requested bit, confidence decoding and the copied I/O. -/
namespace DirectedFlowCutGap.CompactBinarySolver
open BinaryArithmetic (Bits value)
open BinaryNaturalView (decode decode_value decode_paid)
open CompactTapeRequest (request price)
open CompactTapeBudget (allowance)
open BinaryBudgetExpression (costCoefficient)
open PhysicalCoverAccess (Read)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def supply (solve : ℕ → Bits → Bits → Read Bits) (s k t : Bits) : Read Bits :=
  let confidence := decode k
  let result := solve confidence.1 s t
  (result.1,confidence.2+result.2+4)

def vertex := supply CompactCopiedIO.vertex
def edge := supply CompactCopiedIO.edge

def length (s k : Bits) := value (request s k).1

/-- Mathematical accounting for one request and one supplied tape.
The request length and this sum are specification quantities. Evaluating
the sum itself is outside the solver. The caller supplies fair bits. -/
def charge (s k : Bits) (out : Read Bits) :=
  (request s k).2 + length s k + out.2

theorem length_eq (s k : Bits) : length s k = allowance (s.length+value k) :=
  (CompactTapeRequest.spec s k).1

theorem outputs (s k t : Bits) :
    (vertex s k t).1 = (CompactPaidFrame.vertex (value k) s t).1 ∧
    (edge s k t).1 = (CompactPaidFrame.edge (value k) s t).1 := by
  simp only [vertex,edge,supply,decode_value,CompactCopiedIO.vertex,CompactCopiedIO.edge,
    CompactCopiedIO.value,and_self]

noncomputable def budget (p : Polynomial ℕ) :=
  price (C (costCoefficient CompactTapeRequest.formula)) X + allowance X +
    (16*(X+1)^2+p+4)

attribute [local irreducible] CompactTapeRequest.formula allowance in
private theorem bound (p : Polynomial ℕ) (s k t : Bits)
    (solve : ℕ → Bits → Bits → Read Bits)
    (ok : (solve (value k) s t).2 ≤ p.eval (s.length+value k)) :
    charge s k (supply solve s k t) ≤ (budget p).eval (s.length+k.length+value k) := by
  let x := s.length+k.length+value k
  have small : s.length+value k ≤ x := by unfold x; omega
  have wide : s.length+k.length ≤ x := by unfold x; omega
  have kw : k.length ≤ x := by unfold x; omega
  have load := (CompactTapeRequest.spec s k).2.2
  have ask : length s k ≤ allowance x := by
    rw [length_eq,← CompactTapeBudget.eval,← CompactTapeBudget.eval x]
    exact eval_mono _ small
  have dec := decode_paid k
  have fee := ok.trans (eval_mono p small)
  change _ ≤ (budget p).eval x
  simp only [charge,supply,decode_value,budget,price,eval_add,eval_pow,eval_mul,eval_one,
    eval_ofNat,eval_C,eval_X,CompactTapeBudget.eval]
  refine Nat.add_le_add (Nat.add_le_add (load.trans ?_) ask)
    (Nat.add_le_add_right (Nat.add_le_add (dec.trans ?_) fee) 4)
  · unfold price
    gcongr
  · gcongr

theorem polynomial : ∃ p : Polynomial ℕ, ∀ (s k t : Bits), t.length = length s k →
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      charge s k (vertex s k t) ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      charge s k (edge s k t) ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,hp⟩ := CompactCopiedIO.paired
  refine ⟨budget p,fun s k t ht => ?_⟩
  obtain ⟨v,e⟩ := hp (value k) s t (ht.trans (length_eq s k))
  exact ⟨fun D parsed => bound p s k t CompactCopiedIO.vertex (v D parsed).2,
    fun D parsed => bound p s k t CompactCopiedIO.edge (e D parsed).2⟩

end DirectedFlowCutGap.CompactBinarySolver
