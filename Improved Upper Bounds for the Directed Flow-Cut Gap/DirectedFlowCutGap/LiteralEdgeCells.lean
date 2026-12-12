import DirectedFlowCutGap.MeasuredRescaleWire

/-! The literal edge input contains a separate cost row for every
coordinate, regardless of the graph's actual support. -/
namespace DirectedFlowCutGap.LiteralEdgeCells

open BinaryArithmetic (Bits)
open EncodedVertexInput (Table readTables readFraction readDemand readMatrixRow)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private theorem map_length {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (hit : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map List.length) hit.symm
  | cons a as ih =>
    cases cell : f a with
    | none => simp [cell] at hit
    | some b =>
      cases rest : as.mapM f with
      | none => simp [cell,rest] at hit
      | some bs =>
        simp [List.mapM_cons,cell,rest] at hit
        rw [← hit,List.length_cons,List.length_cons,ih rest]

private theorem cost_count {C M D : Table} {n : ℕ} {input : EncodedEdgeInput.Input n}
    (ok : EncodedEdgeInput.assemble C M D = some ⟨n,input⟩) : n*n = C.length := by
  unfold EncodedEdgeInput.assemble at ok
  obtain ⟨frame,accepted,eq⟩ := Option.map_eq_some_iff.mp ok
  have dim : M.length = n := congrArg Sigma.fst eq
  rw [← dim]
  let k := M.length
  change (do
    let costs ← C.mapM readFraction
    let rows ← M.mapM (readMatrixRow k)
    let pairs ← D.mapM (readDemand k)
    if h : costs.length = k*k ∧ rows.length = k then
      some (⟨⟨rows.toArray,by simpa using h.2⟩,pairs,⟨costs.toArray,by simpa using h.1⟩⟩ :
        EncodedEdgeInput.Input k)
    else none) = some frame at accepted
  obtain ⟨costs,read,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨rows,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pairs,_,endOfFrame⟩ := Option.bind_eq_some_iff.mp rest
  split at endOfFrame
  · rename_i size
    exact size.1.symm.trans (map_length _ read)
  · cases endOfFrame

theorem parse_bound {source : Bits} {n : ℕ} {input : EncodedEdgeInput.Input n}
    (parsed : EncodedEdgeInput.parse source = some ⟨n,input⟩) : n*n < source.length := by
  unfold EncodedEdgeInput.parse at parsed
  obtain ⟨⟨C,M,D,tail⟩,read,rest⟩ := Option.bind_eq_some_iff.mp parsed
  dsimp only at rest
  split at rest
  · have encoded := ChargedSourceTables.tables_wire ((ChargedSourceTables.tables_value source).trans read)
    rw [cost_count rest,encoded,PackingSourceInput.encode,List.append_assoc,List.append_assoc]
    exact EncodedVertexInput.table_prefix_has_fuel _ _
  · cases rest

theorem unpack_bound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) : n*n < source.length := by
  unfold MeasuredRescaleWire.unpack at parsed
  obtain ⟨⟨m,D⟩,ok,matched⟩ := Option.map_eq_some_iff.mp parsed
  have dim : m = n := congrArg Sigma.fst matched
  rw [← dim]
  exact parse_bound (Option.filter_eq_some_iff.mp ok).1

end DirectedFlowCutGap.LiteralEdgeCells
