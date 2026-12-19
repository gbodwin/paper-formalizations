import DirectedFlowCutGap.SequentialMaskBridge
import DirectedFlowCutGap.TypedFrameWrite
import DirectedFlowCutGap.PhysicalIntegerRoundingCost

/-! Read a cut from list storage and feed the guarded addressed writer.
The untrusted dimension controls the writer only after a successful check.
Noncanonical dimension words are normalized on output. -/
namespace DirectedFlowCutGap.SequentialCutFrame
open BinaryArithmetic (Bits value)
open BinaryNaturalView (decode decode_value decode_paid)
open SequentialMaskRead (Square exactRead grid bound gridBound)
open SequentialMaskBridge (extent)
open SequentialResultScan (budget step)
open MeasuredPairedOutputCodec (Fields)
open PairedFrameCodec (limit inputBits)
open FamilyInputProgram (bits)
open Polynomial

def fields (rows : List Bits) : Fields := ⟨[false,false],rows⟩

def frame (dim : Bits) (rows : List Bits) (rest : Bits) :=
  PairedFrameMachine.frame (value dim).bits [false,false] rows ++ rest

def finish (dim rest : Bits) (checked : Option (List Bits) × ℕ) : Option Bits × ℕ :=
  match checked.1 with
  | none => (none,checked.2+6)
  | some rows =>
    let n := decode dim
    let output := TypedFrameWrite.run n.1 (fields rows,0) rest
    (output.1,checked.2+n.2+output.2+12)

def vertex (row dim rest : Bits) :=
  let x := exactRead row dim
  finish dim rest (x.1.map (fun r => [r]),x.2+4)

def edge (rows : List Bits) (dim rest : Bits) := finish dim rest (grid rows dim)

private theorem total_bits {n : ℕ} (rows : List Bits) (h : ∀ a ∈ rows, a.length = n) :
    bits rows = rows.length*n := by
  induction rows with
  | nil => simp [bits]
  | cons a rows ih =>
    rw [List.forall_mem_cons] at h
    simp only [bits,h.1,ih h.2,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem grid_fits {rows : List Bits} {n : ℕ} (h : Square rows n) :
    (inputBits n (fields rows)).length ≤ limit n := by
  have hn : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [inputBits,fields,PairedFrameStream.size,bits,List.length_cons,List.length_nil,
    total_bits rows h.2,h.1,limit,Nat.mul_assoc]
  omega

private theorem row_fits {row : Bits} {n : ℕ} (h : row.length = n) :
    (inputBits n (fields [row])).length ≤ limit n := by
  have hn : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [inputBits,fields,PairedFrameStream.size,bits,List.length_cons,List.length_nil,h,limit]
  omega

attribute [local irreducible] TypedFrameWrite.run PairedFrameWrite.run in
private theorem write_bound : ∃ p : Polynomial ℕ, ∀ n rows rest,
    (inputBits n (fields rows)).length ≤ limit n →
    (TypedFrameWrite.run n (fields rows,0) rest).1 =
      some (PairedFrameMachine.frame n.bits [false,false] rows ++ rest) ∧
    (TypedFrameWrite.run n (fields rows,0) rest).2 ≤ p.eval n := by
  obtain ⟨q,hq⟩ := PairedFrameAddressed.polynomial
  refine ⟨4*limit X + q + 8 + TypedFrameWrite.extra X,fun n rows rest fits => ?_⟩
  have ev : (4*limit X + q + 8 + TypedFrameWrite.extra X).eval n =
      4*limit n + PairedFrameAddressed.budget n + 8 + TypedFrameWrite.extra n := by
    simp only [limit,TypedFrameWrite.extra,TypedFrameFields.price,BinaryResultScan.budget,
      BinaryResultScan.step,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one,hq]
  rw [ev]
  exact TypedFrameWrite.transfer (n:=n) (rest:=rest) (data:=(fields rows,0))
    (fields:=fields rows) ⟨rfl,Nat.zero_le _⟩ (PairedFrameWrite.run_spec _ _ fits)

def allowance {R : Type*} [Semiring R] (size : R) :=
  gridBound size size + bound size size + 4 + 16*(size+1)^2 + 12

attribute [local irreducible] TypedFrameWrite.run in
private theorem finish_spec : ∃ p : Polynomial ℕ,
    ∀ (rows : List Bits) (dim rest : Bits) (checked : Option (List Bits) × ℕ)
      (valid : Prop) [Decidable valid] (s : ℕ),
    checked.1 = (if valid then some rows else none) →
    checked.2 ≤ gridBound s s + bound s s + 4 →
    dim.length ≤ s →
    (valid → (inputBits (value dim) (fields rows)).length ≤ limit (value dim)) →
    (valid → value dim ≤ s) →
    (finish dim rest checked).1 = (if valid then some (frame dim rows rest) else none) ∧
    (finish dim rest checked).2 ≤ p.eval s := by
  obtain ⟨p,h⟩ := write_bound
  refine ⟨p+allowance X,fun rows dim rest checked valid _ s eq paid width fits small => ?_⟩
  have ev : (allowance X).eval s = allowance s := by
    simp only [allowance,gridBound,bound,budget,step,eval_add,eval_mul,eval_X,eval_pow,
      eval_one,eval_ofNat]
  rw [eval_add,ev,finish,eq]
  by_cases good : valid
  · have dec := (decode_paid dim).trans (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2))
    obtain ⟨out,cost⟩ := h _ _ rest (fits good)
    have fee := cost.trans (PhysicalIntegerRoundingCost.eval_mono p (small good))
    simp only [good,ite_true,decode_value,out,frame,true_and,allowance]
    omega
  · simp only [good,ite_false,true_and,allowance]
    omega

/-- A single recorded-work bound for both models on arbitrary storage.
The argument counts stored bits, row references and dimension width.
No term depends on the suffix length or on the decoded value of a
malformed dimension. -/
theorem both : ∃ p : Polynomial ℕ, ∀ (dim rest : Bits),
    (∀ row : Bits,
      (vertex row dim rest).1 =
        (if row.length = value dim then some (frame dim [row] rest) else none) ∧
      (vertex row dim rest).2 ≤ p.eval (row.length + dim.length)) ∧
    (∀ rows : List Bits,
      ((edge rows dim rest).1 = some (frame dim rows rest) ↔ Square rows (value dim)) ∧
      ((edge rows dim rest).1 = none ↔ ¬ Square rows (value dim)) ∧
      (edge rows dim rest).2 ≤ p.eval (extent rows dim)) := by
  classical
  obtain ⟨p,h⟩ := finish_spec
  refine ⟨p,fun dim rest => ⟨fun row => ?_,fun rows => ?_⟩⟩
  · let s := row.length + dim.length
    obtain ⟨eq,fee⟩ := SequentialMaskRead.exact_spec row dim
      (show row.length ≤ s by unfold s; omega) (show dim.length ≤ s by unfold s; omega)
    unfold vertex
    apply h [row] dim rest _ (row.length = value dim) s
    · dsimp only
      rw [eq]
      split <;> rfl
    · dsimp only
      omega
    · unfold s; omega
    · exact row_fits
    · unfold s; omega
  · let s := extent rows dim
    have height : rows.length ≤ s := by unfold s extent; omega
    have width : dim.length ≤ s := by unfold s extent; omega
    have size (row) (mem : row ∈ rows) : row.length ≤ s := by
      have le := List.single_le_sum (fun x _ => Nat.zero_le x) row.length
        (List.mem_map_of_mem (f:=List.length) mem)
      unfold s extent
      omega
    obtain ⟨yes,no,cost⟩ := SequentialMaskRead.grid_spec rows dim height size width
    have eq : (grid rows dim).1 =
        (if Square rows (value dim) then some rows else none) := by
      split
      · exact yes.mpr (by assumption)
      · exact no.mpr (by assumption)
    obtain ⟨out,paid⟩ := h rows dim rest (grid rows dim) (Square rows (value dim)) s
      eq (by omega) width grid_fits (fun valid => valid.1 ▸ height)
    refine ⟨?_,?_,paid⟩ <;> rw [edge,out] <;> split <;> simp_all only [reduceCtorEq,
      not_false_eq_true,iff_self,not_true_eq_false]

open RetainedGridState (Flags PairFlags)

/-- The supplied count can have any number of redundant high zero bits.
The returned frame decodes with exactly the supplied suffix. -/
theorem decoded {n : ℕ} (dim rest : Bits) (count : value dim = n)
    (v : Flags n) (e : PairFlags n) :
    (vertex v.toList dim rest).1.bind MeasuredPairedOutputCodec.readVertex =
      some ⟨n,.cut v,rest⟩ ∧
    (edge (e.toList.map Vector.toList) dim rest).1.bind MeasuredPairedOutputCodec.readEdge =
      some ⟨n,.cut e,rest⟩ := by
  obtain ⟨_,h⟩ := both
  have valid : Square (e.toList.map Vector.toList) (value dim) := by
    rw [count]
    refine ⟨by simp,fun row mem => ?_⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact Vector.length_toList ..
  have vout := ((h dim rest).1 v.toList).1
  rw [ite_eq_left ((Vector.length_toList ..).trans count.symm)] at vout
  have eout := ((h dim rest).2 _).1.mpr valid
  rw [vout,eout,Option.bind_some,Option.bind_some]
  have vframe : frame dim [v.toList] rest =
      (MeasuredPairedOutputCodec.vertex ⟨n,.cut v,rest⟩).1 := by
    rw [MeasuredPairedOutputCodec.vertex_fields,frame,count]
    rfl
  have eframe : frame dim (e.toList.map Vector.toList) rest =
      (MeasuredPairedOutputCodec.edge ⟨n,.cut e,rest⟩).1 := by
    rw [MeasuredPairedOutputCodec.edge_fields,frame,count]
    rfl
  rw [vframe,eframe,MeasuredPairedOutputCodec.vertex_spec,MeasuredPairedOutputCodec.edge_spec]
  exact ⟨rfl,rfl⟩

end DirectedFlowCutGap.SequentialCutFrame
