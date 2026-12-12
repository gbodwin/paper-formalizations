import DirectedFlowCutGap.StoredFamilyDraw
import DirectedFlowCutGap.BinaryResidualDraw
import DirectedFlowCutGap.BinaryCounterMaterialization

/-! Store literal cut frames without their suffix. The resulting words are
independent of the random tape. Account for building every frame, even when
the rejection procedure will later run out of bits. -/
namespace DirectedFlowCutGap.StoredResidualFrames
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut emit)
open MeasuredPairedOutputCodec (edge_cut_prefix_length edge_cut_suffix edge_paid)
open BinaryCounterMaterialization (appendCopy appendCopy_spec)
open Polynomial
variable {n : ℕ}

def frame (paid : Adjacency n) (cut : Cut n) : Bits × ℕ :=
  emit paid ((cut,false),([],0))

def width {R : Type*} [Semiring R] (x : R) : R := x*(2*x+3)+3

def fee {R : Type*} [Semiring R] (x : R) : R :=
  SelectedResidualMask.budget x+MeasuredPairedOutputCodec.budget x+2

theorem frame_spec (paid : Adjacency n) (cut : Cut n) :
    (frame paid cut).1.length ≤ width n ∧ (frame paid cut).2 ≤ fee n :=
  ⟨edge_cut_prefix_length (SelectedResidualMask.build paid cut).1,
    Nat.add_le_add_right (Nat.add_le_add (SelectedResidualMask.build_paid paid cut)
      (edge_paid ⟨n,.cut (SelectedResidualMask.build paid cut).1,[]⟩)) 2⟩

def finish (r : DefaultDrawProjection.Result Bits) : Bits × ℕ :=
  appendCopy r.1.1 r.2.1

theorem finish_spec (paid : Adjacency n) (answer : DefaultDrawProjection.Result (Cut n)) :
    let r := DefaultDrawProjection.project (fun cut => (frame paid cut).1) answer
    (finish r).1 = (emit paid answer).1 ∧ (finish r).2 ≤ 2*width n+1 := by
  change (appendCopy (frame paid answer.1.1).1 answer.2.1).1 = _ ∧
    (appendCopy (frame paid answer.1.1).1 answer.2.1).2 ≤ _
  rw [(appendCopy_spec ..).1,(appendCopy_spec ..).2]
  exact ⟨(edge_cut_suffix (SelectedResidualMask.build paid answer.1.1).1 answer.2.1).symm,
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (frame_spec paid answer.1.1).1) 1⟩

def build (paid : Adjacency n) : List (Cut n) → List Bits × ℕ
  | [] => ([],4)
  | cut::xs =>
    let last := build paid xs
    let item := frame paid cut
    (item.1::last.1,last.2+item.2+8)

def rows (paid : Adjacency n) (xs : List (Cut n)) := xs.map fun c => (frame paid c).1

theorem build_spec (paid : Adjacency n) (xs : List (Cut n)) :
    (build paid xs).1 = rows paid xs ∧
    (build paid xs).2 ≤ 4+xs.length*(fee n+8) ∧
    StoredFamilyPolynomial.size (rows paid xs) ≤ xs.length*(1+width n) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [build],by simp [StoredFamilyPolynomial.size,rows]⟩
  | cons x xs ih =>
    obtain ⟨eq,charge,len⟩ := ih
    obtain ⟨w,f⟩ := frame_spec paid x
    simp only [build,eq,rows,List.map_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      StoredFamilyPolynomial.size,List.sum_cons] at len ⊢
    exact ⟨trivial,by omega,by omega⟩

theorem width_eval (p : Polynomial ℕ) (x : ℕ) : (width p).eval x = width (p.eval x) := by
  simp only [width,eval_add,eval_mul,eval_ofNat]

theorem fee_eval (p : Polynomial ℕ) (x : ℕ) : (fee p).eval x = fee (p.eval x) := by
  simp only [fee,eval_add,eval_ofNat,SelectedResidualMask.budget_eval,MeasuredPairedOutputCodec.budget_eval]

end DirectedFlowCutGap.StoredResidualFrames
