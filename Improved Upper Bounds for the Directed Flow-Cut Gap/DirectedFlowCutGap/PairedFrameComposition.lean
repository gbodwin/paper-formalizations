import DirectedFlowCutGap.PairedFrameWrite
import DirectedFlowCutGap.PhysicalIntegerRoundingCost

/-! Route a typed solver result through the addressed output machine.
The solver's earlier charge is retained on every branch, including rejection. -/
namespace DirectedFlowCutGap.PairedFrameComposition
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def finish {A : Type} (emit : A → Read Bits) (prior : Read A) : Read Bits :=
  match prior.1 with
  | none => (none,prior.2+4)
  | some a =>
    let out := emit a
    (out.1,prior.2+out.2+4)

theorem finish_spec {A : Type} {p : Polynomial ℕ} (dim : A → ℕ) (emit : A → Read Bits)
    (code : A → Bits × ℕ)
    (ok : ∀ a, (emit a).1 = some (code a).1 ∧ (emit a).2 ≤ p.eval (dim a))
    (prior : Read A) (n : ℕ)
    (fits : ∀ a, prior.1 = some a → dim a ≤ n) :
    (finish emit prior).1 = prior.1.map (fun a => (code a).1) ∧
    (finish emit prior).2 ≤ prior.2 + p.eval n + 4 := by
  cases h : prior.1 with
  | none => simp only [finish,h,Option.map_none]; exact ⟨trivial,by omega⟩
  | some a =>
    obtain ⟨eq,paid⟩ := ok a
    simp only [finish,h,Option.map_some]
    exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add_left (paid.trans (eval_mono p (fits a h))) _) 4⟩

def vertex (prior : Read VertexOutput) := finish
  (fun r : VertexOutput => PairedFrameWrite.vertex r.2.1 r.2.2) prior

def edge (prior : Read EdgeOutput) := finish
  (fun r : EdgeOutput => PairedFrameWrite.edge r.2.1 r.2.2) prior

attribute [local irreducible] PairedFrameWrite.vertex PairedFrameWrite.edge
  MeasuredPairedOutputCodec.vertex MeasuredPairedOutputCodec.edge in
theorem both : ∃ p : Polynomial ℕ, ∀ n : ℕ,
    (∀ prior : Read VertexOutput, (∀ a, prior.1 = some a → a.1 ≤ n) →
      (vertex prior).1 = prior.1.map (fun a => (MeasuredPairedOutputCodec.vertex a).1) ∧
      (vertex prior).2 ≤ prior.2 + p.eval n + 4) ∧
    (∀ prior : Read EdgeOutput, (∀ a, prior.1 = some a → a.1 ≤ n) →
      (edge prior).1 = prior.1.map (fun a => (MeasuredPairedOutputCodec.edge a).1) ∧
      (edge prior).2 ≤ prior.2 + p.eval n + 4) := by
  obtain ⟨p,h⟩ := PairedFrameWrite.both
  refine ⟨p,fun n => ⟨?_,?_⟩⟩
  · intro prior fits
    exact finish_spec (p:=p) Sigma.fst
      (fun r : VertexOutput => PairedFrameWrite.vertex r.2.1 r.2.2) MeasuredPairedOutputCodec.vertex
      (fun r => (h r.1 r.2.2).1 r.2.1) prior n fits
  · intro prior fits
    exact finish_spec (p:=p) Sigma.fst
      (fun r : EdgeOutput => PairedFrameWrite.edge r.2.1 r.2.2) MeasuredPairedOutputCodec.edge
      (fun r => (h r.1 r.2.2).2 r.2.1) prior n fits

end DirectedFlowCutGap.PairedFrameComposition
