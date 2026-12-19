import DirectedFlowCutGap.CompactPrefixValid
import DirectedFlowCutGap.CompactPrefixCost

/-! Charge a retry even when the tape is short. Only the first
successful frame must fit the output bound, with no unused suffix. -/
namespace DirectedFlowCutGap.CompactPrefixProbe
open BinaryArithmetic (Bits value)
open CompactPrefixFrames (encodeV encodeE)
open CompactCanonicalOutput (Fits)
open CompactTapeBudget (allowance)
open PairedFrameCodec (limit)
open BinaryNaturalView (decode_value decode_paid)
open PhysicalIntegerRoundingCost (eval_mono)
open CompactBinarySolver (vertex edge)
open Polynomial

theorem shortV {n : ℕ} (a : EncodedVertexSolver.Output n) :
    (encodeV a []).length ≤ limit n := by
  rw [encodeV,MeasuredPairedOutputCodec.vertex_fields,List.append_nil]
  exact (PairedFrameStream.shorter _ _ _).trans (PairedFrameCodec.vertex_bound a)

theorem shortE {n : ℕ} (a : EncodedEdgeSolver.Output n) :
    (encodeE a []).length ≤ limit n := by
  rw [encodeE,MeasuredPairedOutputCodec.edge_fields,List.append_nil]
  exact (PairedFrameStream.shorter _ _ _).trans (PairedFrameCodec.edge_bound a)

noncomputable def pay (p : Polynomial ℕ) :=
  16*(X+1)^2 + (p + 4*(X + allowance X + limit X) + 9) + 4

attribute [local irreducible] allowance in
private theorem bound (p : Polynomial ℕ) {n : ℕ} (s k t : Bits)
    (solve : ℕ → Bits → Bits → PhysicalCoverAccess.Read Bits)
    (hn : n ≤ s.length) (ht : t.length ≤ allowance (s.length+k.length+value k))
    (paid : (solve (value k) s t).2 ≤ p.eval (s.length+value k))
    (fit : Fits (solve (value k) s t).1 (limit n)) :
    (CompactBinarySolver.supply (fun κ => CompactCopiedIO.run (solve κ)) s k t).2 ≤
      (pay p).eval (s.length+k.length+value k) := by
  let x := s.length+k.length+value k
  have small : s.length+value k ≤ x := by unfold x; omega
  have sz : s.length ≤ x := by omega
  have kw : k.length ≤ x := by unfold x; omega
  have size : n ≤ x := hn.trans sz
  have copy := CompactCopiedIO.cost (solve (value k)) s t fit
  have price := paid.trans (eval_mono p small)
  change _ ≤ (pay p).eval x
  change t.length ≤ allowance x at ht
  simp only [pay,CompactBinarySolver.supply,decode_value,eval_add,eval_mul,eval_ofNat,eval_X,
    eval_pow,eval_one,CompactTapeBudget.eval,limit]
  refine Nat.add_le_add_right (Nat.add_le_add ((decode_paid k).trans ?_) (copy.trans ?_)) 4
  · gcongr
  · unfold limit
    gcongr

theorem paired : ∃ p : Polynomial ℕ, ∀ s k : Bits, ∀ n ≤ s.length, ∀ t : Bits,
    t.length ≤ allowance (s.length+k.length+value k) →
    (Fits (vertex s k t).1 (limit n) → (vertex s k t).2 ≤ p.eval (s.length+k.length+value k)) ∧
    (Fits (edge s k t).1 (limit n) → (edge s k t).2 ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,h⟩ := CompactPaidFrame.paired
  refine ⟨pay p,fun s k n hn t ht => ?_⟩
  have fee := (h (value k) s t).2.2
  rw [(CompactBinarySolver.outputs s k t).1,(CompactBinarySolver.outputs s k t).2]
  exact ⟨bound p s k t CompactPaidFrame.vertex hn ht ((Nat.le_add_right ..).trans fee),
    bound p s k t CompactPaidFrame.edge hn ht ((Nat.le_add_left ..).trans fee)⟩

end DirectedFlowCutGap.CompactPrefixProbe
