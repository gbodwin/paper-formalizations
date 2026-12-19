import DirectedFlowCutGap.CompactCanonicalOutput
import DirectedFlowCutGap.EncodedSequenceAccess

/-! Explicit list copies at the three external interfaces. The output
copy includes every unused random bit. Internal storage costs remain
those of the underlying recorded-work model. -/
namespace DirectedFlowCutGap.CompactCopiedIO
open BinaryArithmetic (Bits)
open EncodedSequenceAccess (copyBits copyBits_spec BitsCopyExec copyBits_exec)
open CompactTapeBudget (allowance)
open PairedFrameCodec (limit)
open CompactCanonicalOutput (Fits)
open PhysicalCoverAccess (Read)
open Polynomial

def write (result : Read Bits) : Read Bits :=
  match result.1 with
  | none => (none,result.2 + 2)
  | some frame =>
    let out := copyBits frame
    (some out.1,result.2 + out.2 + 2)

def run (solve : Bits → Bits → Read Bits) (s t : Bits) : Read Bits :=
  let a := copyBits s
  let b := copyBits t
  let c := write (solve a.1 b.1)
  (c.1,a.2 + b.2 + c.2 + 4)

def vertex (κ : ℕ) := run (CompactPaidFrame.vertex κ)
def edge (κ : ℕ) := run (CompactPaidFrame.edge κ)

/-- The three traversal derivations describe full copies. Rejection
has no third traversal. -/
theorem copies (solve : Bits → Bits → Read Bits) (s t : Bits) :
    ∃ a b c, BitsCopyExec s s a ∧ BitsCopyExec t t b ∧
      (match (solve s t).1 with
       | none => c = 0
       | some f => BitsCopyExec f f c) ∧
      run solve s t = ((solve s t).1,a + b + ((solve s t).2 + c + 2) + 4) := by
  have cp (x : Bits) : BitsCopyExec x x (4*x.length+1) := by
    simpa only [(copyBits_spec x).1,(copyBits_spec x).2] using copyBits_exec x
  simp only [run,(copyBits_spec s).1,(copyBits_spec s).2,(copyBits_spec t).1,(copyBits_spec t).2]
  cases h : (solve s t).1 with
  | none => exact ⟨_,_,0,cp s,cp t,rfl,by simp only [write,h,Nat.add_zero]⟩
  | some f =>
    exact ⟨_,_,_,cp s,cp t,cp f,by simp only [write,h,(copyBits_spec f).1,(copyBits_spec f).2]⟩

theorem value (solve : Bits → Bits → Read Bits) (s t : Bits) :
    (run solve s t).1 = (solve s t).1 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := copies solve s t
  rw [h]

theorem cost (solve : Bits → Bits → Read Bits) (s t : Bits) {b : ℕ}
    (fit : Fits (solve s t).1 b) :
    (run solve s t).2 ≤ (solve s t).2 + 4*(s.length + t.length + b) + 9 := by
  obtain ⟨i,j,k,hi,hj,hk,eq⟩ := copies solve s t
  have price {x : Bits} {q : ℕ} (h : BitsCopyExec x x q) :
      q = 4*x.length+1 := h.result.2.trans (copyBits_spec x).2
  rw [eq,price hi,price hj]
  have cap : k ≤ 4*b+1 := by
    cases h : (solve s t).1 with
    | none => simp only [h] at hk; omega
    | some f =>
      simp only [h] at hk
      rw [price hk]
      have := fit f h
      omega
  dsimp only
  omega

noncomputable def overhead : Polynomial ℕ := 4*(X + allowance X + (limit X + allowance X)) + 9

private theorem bound {n κ : ℕ} (solve : Bits → Bits → Read Bits) (s t : Bits)
    (hn : n ≤ s.length) (ht : t.length = allowance (s.length+κ))
    (fits : Fits (solve s t).1 (limit n + t.length)) :
    (run solve s t).2 ≤ (solve s t).2 + overhead.eval (s.length+κ) := by
  apply (cost solve s t fits).trans
  rw [Nat.add_assoc]
  have small : n ≤ s.length+κ := by omega
  have wide : s.length ≤ s.length+κ := by omega
  simp only [overhead,eval_add,eval_mul,eval_X,eval_ofNat,CompactTapeBudget.eval,limit,ht]
  gcongr

/-- One common polynomial includes copying the complete input, the
prescribed tape and the complete encoded result, including the suffix. -/
theorem paired : ∃ p : Polynomial ℕ, ∀ κ (s t : Bits), t.length = allowance (s.length+κ) →
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
      EncodedVertexInput.parse s = some ⟨n,D⟩ →
      (vertex κ s t).1 = (CompactPaidFrame.vertex κ s t).1 ∧
      (vertex κ s t).2 ≤ p.eval (s.length+κ)) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      (edge κ s t).1 = (CompactPaidFrame.edge κ s t).1 ∧
      (edge κ s t).2 ≤ p.eval (s.length+κ)) := by
  obtain ⟨p,h⟩ := CompactPaidFrame.paired
  refine ⟨p+overhead,fun κ s t ht => ?_⟩
  have fee := (h κ s t).2.2
  rw [eval_add]
  constructor
  · intro n D parsed
    have size := (ChargedSourceAssembly.vertex_dimensions
      ((ChargedSourceAssembly.vertex_value s).trans parsed)).1
    have fit := CompactCanonicalOutput.vertex_length κ D s t parsed
      ((CompactTapeBudget.vertex κ D s parsed).trans ht.ge)
    exact ⟨value _ s t,(bound _ s t size ht fit).trans
      (Nat.add_le_add_right ((Nat.le_add_right ..).trans fee) _)⟩
  · intro n D parsed
    have size := (ChargedSourceAssembly.edge_dimensions
      ((ChargedSourceAssembly.edge_value s).trans parsed)).1
    have fit := CompactCanonicalOutput.edge_length κ D s t parsed
      ((CompactTapeBudget.edge κ D s parsed).trans ht.ge)
    exact ⟨value _ s t,(bound _ s t size ht fit).trans
      (Nat.add_le_add_right ((Nat.le_add_left ..).trans fee) _)⟩

end DirectedFlowCutGap.CompactCopiedIO
