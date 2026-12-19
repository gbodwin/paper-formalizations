import DirectedFlowCutGap.AddressedFractionalWires
import DirectedFlowCutGap.EncodedVertexInput
import DirectedFlowCutGap.BinaryNaturalView

/-! Return literal solver output bits. Each frame stores the original
dimension, an outcome tag and its payload, followed by the untouched
unread random tape. -/
namespace DirectedFlowCutGap.MeasuredPairedOutputCodec

open BinaryArithmetic (Bits value)
open RetainedGridState (Flags PairFlags)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open Polynomial

private def writeWord (rest : Bits) : Bits → Bits × Nat
  | [] => (false :: rest, 2)
  | b :: more =>
    let written := writeWord rest more
    (true :: b :: written.1, written.2 + 4)

private theorem word_value (bits rest : Bits) :
    (writeWord rest bits).1 = SelfDelimitedWordProgram.encode bits ++ rest := by
  induction bits with
  | nil => rfl
  | cons b more ih => simp only [writeWord, SelfDelimitedWordProgram.encode, List.cons_append, ih]

private theorem word_paid (bits rest : Bits) : (writeWord rest bits).2 = 4 * bits.length + 2 := by
  induction bits with
  | nil => rfl
  | cons b more ih =>
    simp only [writeWord, ih, List.length_cons]
    omega

private def writeNat (n : Nat) (rest : Bits) : Bits × Nat :=
  let encoded := BinaryNaturalView.encode n
  let written := writeWord rest encoded.1
  (written.1, encoded.2 + written.2 + 4)

private def readNat (source : Bits) : Option (Nat × Bits) :=
  (EncodedVertexInput.readWord source).map fun (bits, rest) => (value bits, rest)

private theorem nat_roundtrip (n : Nat) (rest : Bits) : readNat (writeNat n rest).1 = some (n,rest) := by
  simp only [readNat, writeNat, word_value, EncodedVertexInput.readWord_prefix,
    Option.map_some, BinaryNaturalView.encode_value]

private def numberBudget {R : Type*} [Semiring R] (n : R) : R := 16*(n+1)^2+4*n+6

private theorem nat_paid {m n : Nat} (fit : m ≤ n) (rest : Bits) :
    (writeNat m rest).2 ≤ numberBudget n := by
  have width : m.size ≤ n :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans fit
  have code := BinaryNaturalView.encode_paid m
  have power := Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2
  change (BinaryNaturalView.encode m).2 + (writeWord rest (BinaryNaturalView.encode m).1).2 + 4 ≤ numberBudget n
  rw [word_paid, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len]
  unfold numberBudget
  omega

private def writePair {n : Nat} (pair : Fin n × Fin n) (rest : Bits) : Bits × Nat :=
  let last := writeNat pair.2.val rest
  let first := writeNat pair.1.val last.1
  (first.1, last.2 + first.2 + 6)

private def readPair (n : Nat) (source : Bits) : Option ((Fin n × Fin n) × Bits) := do
  let (a, rest) ← readNat source
  let (b, suffix) ← readNat rest
  if fits : a < n ∧ b < n then some ((⟨a, fits.1⟩, ⟨b, fits.2⟩), suffix) else none

private theorem pair_roundtrip {n : Nat} (pair : Fin n × Fin n) (rest : Bits) :
    readPair n (writePair pair rest).1 = some (pair, rest) := by
  rcases pair with ⟨a,b⟩
  simp [readPair, writePair, nat_roundtrip, a.isLt, b.isLt]

private theorem pair_paid {n : Nat} (pair : Fin n × Fin n) (rest : Bits) :
    (writePair pair rest).2 ≤ 2 * numberBudget n + 6 := by
  have a := nat_paid pair.1.isLt.le (writeNat pair.2.val rest).1
  have b := nat_paid pair.2.isLt.le rest
  unfold writePair
  dsimp only
  omega

private def readFlags (n : Nat) (source : Bits) : Option (Flags n × Bits) := do
  let (bits, rest) ← EncodedVertexInput.readWord source
  if d : bits.length = n then some (⟨bits.toArray, by simpa using d⟩, rest) else none

private theorem flags_roundtrip {n : Nat} (flags : Flags n) (rest : Bits) :
    readFlags n (writeWord rest flags.toList).1 = some (flags,rest) := by
  simp [readFlags, word_value, EncodedVertexInput.readWord_prefix, Vector.toArray_toList]

private def writeRows {n : Nat} (rest : Bits) : List (Flags n) → Bits × Nat
  | [] => (rest, 2)
  | row :: more =>
    let later := writeRows rest more
    let written := writeWord later.1 row.toList
    (written.1, later.2 + written.2 + 4)

private def readRows (width : Nat) : Nat → Bits → Option (List (Flags width) × Bits)
  | 0, rest => some ([],rest)
  | count+1, source => do
    let (row,rest) ← readFlags width source
    let (more,suffix) ← readRows width count rest
    some (row :: more,suffix)

private theorem rows_roundtrip {n : Nat} (rows : List (Flags n)) (rest : Bits) :
    readRows n rows.length (writeRows rest rows).1 = some (rows,rest) := by
  induction rows with
  | nil => rfl
  | cons row more ih =>
    simp [writeRows, readRows, flags_roundtrip, ih]

private theorem rows_paid {n : Nat} (rows : List (Flags n)) (rest : Bits) :
    (writeRows rest rows).2 = rows.length * (4*n+6) + 2 := by
  induction rows with
  | nil => simp [writeRows]
  | cons row more ih =>
    simp only [writeRows, word_paid, Vector.length_toList, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def readMask (n : Nat) (source : Bits) : Option (PairFlags n × Bits) := do
  let (rows,rest) ← readRows n n source
  if d : rows.length = n then some (⟨rows.toArray, by simpa using d⟩, rest) else none

private theorem mask_roundtrip {n : Nat} (mask : PairFlags n) (rest : Bits) :
    readMask n (writeRows rest mask.toList).1 = some (mask,rest) := by
  have seen := rows_roundtrip mask.toList rest
  rw [Vector.length_toList] at seen
  simp [readMask, seen, Vector.toArray_toList]

private def wordStep (bit : Bool) (tail : Bits × Nat) : Bits × Nat :=
  (true :: bit :: tail.1, tail.2 + 4)

private theorem foldr_word_eq (rest bits : Bits) :
    bits.foldr wordStep (false :: rest, 2) = writeWord rest bits := by
  induction bits with
  | nil => rfl
  | cons bit more ih => simp only [List.foldr_cons, ih, wordStep, writeWord]

private def writeVectorWord {n : Nat} (rest : Bits) (bits : Flags n) : Bits × Nat :=
  bits.toArray.foldr wordStep (false :: rest, 2)

private theorem writeVectorWord_eq {n : Nat} (rest : Bits) (bits : Flags n) :
    writeVectorWord rest bits = writeWord rest bits.toList := by
  rw [writeVectorWord, ← Array.foldr_toList]
  exact foldr_word_eq rest bits.toList

private def rowStep {n : Nat} (row : Flags n) (tail : Bits × Nat) : Bits × Nat :=
  let encoded := writeVectorWord tail.1 row
  (encoded.1, tail.2 + encoded.2 + 4)

private theorem foldr_rows_eq {n : Nat} (rest : Bits) (rows : List (Flags n)) :
    rows.foldr rowStep (rest, 2) = writeRows rest rows := by
  induction rows with
  | nil => rfl
  | cons row more ih => simp only [List.foldr_cons, ih, rowStep, writeVectorWord_eq, writeRows]

private def writeVectorRows {n : Nat} (rest : Bits) (rows : PairFlags n) : Bits × Nat :=
  rows.toArray.foldr rowStep (rest, 2)

private theorem writeVectorRows_eq {n : Nat} (rest : Bits) (rows : PairFlags n) :
    writeVectorRows rest rows = writeRows rest rows.toList := by
  rw [writeVectorRows, ← Array.foldr_toList]
  exact foldr_rows_eq rest rows.toList

private def vertexBody {n : Nat} (out : EncodedVertexSolver.Output n) (rest : Bits) : Bits × Nat :=
  match out with
  | .cut flags =>
    let write := writeVectorWord rest flags
    (false :: false :: write.1, write.2 + 4)
  | .infeasible pair =>
    let write := writePair pair rest
    (false :: true :: write.1, write.2 + 4)
  | .invalid => (true :: false :: rest, 4)

private def readVertexBody (n : Nat) : Bits → Option (EncodedVertexSolver.Output n × Bits)
  | false :: false :: source => (readFlags n source).map fun (flags,rest) => (.cut flags,rest)
  | false :: true :: source => (readPair n source).map fun (pair,rest) => (.infeasible pair,rest)
  | true :: false :: rest => some (.invalid,rest)
  | _ => none

private theorem vertex_roundtrip {n : Nat} (out : EncodedVertexSolver.Output n) (rest : Bits) :
    readVertexBody n (vertexBody out rest).1 = some (out,rest) := by
  cases out <;> simp only [vertexBody, readVertexBody, writeVectorWord_eq, flags_roundtrip, pair_roundtrip, Option.map_some]

private def edgeBody {n : Nat} (out : EncodedEdgeSolver.Output n) (rest : Bits) : Bits × Nat :=
  match out with
  | .cut flags =>
    let write := writeVectorRows rest flags
    (false :: false :: write.1, write.2 + 4)
  | .infeasible (some pair) =>
    let write := writePair pair rest
    (false :: true :: write.1, write.2 + 4)
  | .infeasible none => (true :: false :: rest, 4)
  | .invalid => (true :: true :: rest, 4)

private def readEdgeBody (n : Nat) : Bits → Option (EncodedEdgeSolver.Output n × Bits)
  | false :: false :: source => (readMask n source).map fun (flags,rest) => (.cut flags,rest)
  | false :: true :: source => (readPair n source).map fun (pair,rest) => (.infeasible (some pair),rest)
  | true :: false :: rest => some (.infeasible none,rest)
  | true :: true :: rest => some (.invalid,rest)
  | _ => none

private theorem edge_roundtrip {n : Nat} (out : EncodedEdgeSolver.Output n) (rest : Bits) :
    readEdgeBody n (edgeBody out rest).1 = some (out,rest) := by
  cases out with
  | cut flags => simp only [edgeBody, readEdgeBody, writeVectorRows_eq, mask_roundtrip, Option.map_some]
  | infeasible witness =>
    cases witness <;> simp only [edgeBody, readEdgeBody, pair_roundtrip, Option.map_some]
  | invalid => rfl

def vertex (result : VertexOutput) : Bits × Nat :=
  let body := vertexBody result.2.1 result.2.2
  let head := writeNat result.1 body.1
  (head.1, head.2 + body.2 + 4)

def edge (result : EdgeOutput) : Bits × Nat :=
  let body := edgeBody result.2.1 result.2.2
  let head := writeNat result.1 body.1
  (head.1, head.2 + body.2 + 4)

def readVertex (source : Bits) : Option VertexOutput := do
  let (n, payload) ← readNat source
  let result ← readVertexBody n payload
  pure ⟨n,result⟩

def readEdge (source : Bits) : Option EdgeOutput := do
  let (n,payload) ← readNat source
  let result ← readEdgeBody n payload
  pure ⟨n,result⟩

theorem vertex_spec (result : VertexOutput) : readVertex (vertex result).1 = some result := by
  rcases result with ⟨n,out,tail⟩
  simp [readVertex, vertex, nat_roundtrip, vertex_roundtrip]

theorem edge_spec (result : EdgeOutput) : readEdge (edge result).1 = some result := by
  rcases result with ⟨n,out,tail⟩
  simp [readEdge, edge, nat_roundtrip, edge_roundtrip]

def budget {R : Type*} [Semiring R] (n : R) : R := 3*numberBudget n+n*(4*n+6)+4*n+24

theorem budget_mono {a b : Nat} (le : a ≤ b) : budget a ≤ budget b := by
  unfold budget numberBudget
  gcongr

theorem budget_eval (p : Polynomial Nat) (x : Nat) : (budget p).eval x = budget (p.eval x) := by
  simp only [budget, numberBudget, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat]

theorem vertex_paid (result : VertexOutput) : (vertex result).2 ≤ budget result.1 := by
  rcases result with ⟨n,out,tail⟩
  have head := nat_paid (m := n) (n := n) le_rfl (vertexBody out tail).1
  change (writeNat n (vertexBody out tail).1).2 + (vertexBody out tail).2 + 4 ≤ budget n
  cases out with
  | cut flags =>
    simp only [vertexBody, writeVectorWord_eq, word_paid, Vector.length_toList] at head ⊢
    unfold budget
    omega
  | infeasible pair =>
    have body := pair_paid pair tail
    simp only [vertexBody] at head ⊢
    unfold budget
    omega
  | invalid =>
    simp only [vertexBody] at head ⊢
    unfold budget
    omega

theorem edge_paid (result : EdgeOutput) : (edge result).2 ≤ budget result.1 := by
  rcases result with ⟨n,out,tail⟩
  have head := nat_paid (m := n) (n := n) le_rfl (edgeBody out tail).1
  change (writeNat n (edgeBody out tail).1).2 + (edgeBody out tail).2 + 4 ≤ budget n
  cases out with
  | cut mask =>
    simp only [edgeBody, writeVectorRows_eq, rows_paid, Vector.length_toList] at head ⊢
    unfold budget
    omega
  | infeasible witness =>
    cases witness with
    | none =>
      simp only [edgeBody] at head ⊢
      unfold budget
      omega
    | some pair =>
      have body := pair_paid pair tail
      simp only [edgeBody] at head ⊢
      unfold budget
      omega
  | invalid =>
    simp only [edgeBody] at head ⊢
    unfold budget
    omega

private theorem writeRows_suffix {n : Nat} (rest : Bits) (rows : List (Flags n)) :
    (writeRows rest rows).1 = (writeRows [] rows).1++rest := by
  induction rows with
  | nil => rfl
  | cons row remaining ih =>
    simp only [writeRows,word_value,ih,List.append_assoc]

theorem edge_cut_suffix {n : Nat} (flags : PairFlags n) (rest : Bits) :
    (edge ⟨n,.cut flags,rest⟩).1 = (edge ⟨n,.cut flags,[]⟩).1++rest := by
  simp only [edge,edgeBody,writeVectorRows_eq,writeNat,word_value,writeRows_suffix rest flags.toList,
    List.cons_append,List.append_assoc]

private theorem writeRows_length {n : Nat} (rest : Bits) (rows : List (Flags n)) :
    (writeRows rest rows).1.length = rows.length*(2*n+1)+rest.length := by
  induction rows with
  | nil => simp [writeRows]
  | cons row remaining ih =>
    simp only [writeRows,word_value,List.length_append,SelfDelimitedWordProgram.encode_length,
      Vector.length_toList,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem edge_cut_prefix_length {n : Nat} (flags : PairFlags n) :
    (edge ⟨n,.cut flags,[]⟩).1.length ≤ n*(2*n+3)+3 := by
  simp only [edge,edgeBody,writeVectorRows_eq,writeNat,word_value,List.length_append,
    SelfDelimitedWordProgram.encode_length,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len,
    List.length_cons,writeRows_length,Vector.length_toList,List.length_nil]
  have width : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [show n*(2*n+3) = n*(2*n+1)+2*n by ring]
  omega


/-- Unframed fields before serialization. Only the tag is emitted without
a word delimiter. The first field of a complete result is the dimension. -/
structure Fields where
  tag : Bits
  rows : List Bits

def vertexFields {n : ℕ} : EncodedVertexSolver.Output n → Fields
  | .cut flags => ⟨[false,false],[flags.toList]⟩
  | .infeasible (u,v) => ⟨[false,true],[u.val.bits,v.val.bits]⟩
  | .invalid => ⟨[true,false],[]⟩

def edgeFields {n : ℕ} : EncodedEdgeSolver.Output n → Fields
  | .cut flags => ⟨[false,false],flags.toList.map Vector.toList⟩
  | .infeasible (some (u,v)) => ⟨[false,true],[u.val.bits,v.val.bits]⟩
  | .infeasible none => ⟨[true,false],[]⟩
  | .invalid => ⟨[true,true],[]⟩

private theorem raw_rows {n : ℕ} (xs : List (Flags n)) (rest : Bits) :
    (writeRows rest xs).1 = (xs.map Vector.toList).flatMap SelfDelimitedWordProgram.encode ++ rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeRows,word_value,ih,List.map_cons,List.flatMap_cons,List.append_assoc]

theorem vertex_fields {n : ℕ} (out : EncodedVertexSolver.Output n) (rest : Bits) :
    (vertex ⟨n,out,rest⟩).1 =
      SelfDelimitedWordProgram.encode n.bits ++ (vertexFields out).tag ++
        (vertexFields out).rows.flatMap SelfDelimitedWordProgram.encode ++ rest := by
  cases out <;>
    simp [vertex,vertexFields,vertexBody,writePair,writeVectorWord_eq,writeNat,word_value,
      BinaryNaturalView.encode_bits]

theorem edge_fields {n : ℕ} (out : EncodedEdgeSolver.Output n) (rest : Bits) :
    (edge ⟨n,out,rest⟩).1 =
      SelfDelimitedWordProgram.encode n.bits ++ (edgeFields out).tag ++
        (edgeFields out).rows.flatMap SelfDelimitedWordProgram.encode ++ rest := by
  cases out with
  | cut mask =>
    simp [edge,edgeFields,edgeBody,writeVectorRows_eq,writeNat,word_value,raw_rows,
      BinaryNaturalView.encode_bits]
  | infeasible opt =>
    cases opt <;>
      simp [edge,edgeFields,edgeBody,writePair,writeNat,word_value,BinaryNaturalView.encode_bits]
  | invalid =>
    simp [edge,edgeFields,edgeBody,writeNat,word_value,BinaryNaturalView.encode_bits]

end DirectedFlowCutGap.MeasuredPairedOutputCodec
