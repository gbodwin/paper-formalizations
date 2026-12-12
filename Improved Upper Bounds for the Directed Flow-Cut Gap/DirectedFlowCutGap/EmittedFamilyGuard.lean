import DirectedFlowCutGap.AddressedGuardedRun

/-! Consume actual request and emit events in a single traversal. Failure
on a missing bit discards the whole output. The final physical suffix
is shared unchanged, even when it is much longer than the event trace. -/
namespace DirectedFlowCutGap.EmittedFamilyGuard
open BinaryArithmetic ImmutableReferenceSimulation

def collect (rest : Bits) : List Event → Bits → Option Bits × ℕ
  | [], _ => (some rest,4)
  | .request _ :: _, [] => (none,8)
  | .request _ :: more, _::tape =>
    let later := collect rest more tape
    (later.1,later.2+8)
  | .emit bit :: more, tape =>
    let later := collect rest more tape
    (later.1.map (bit :: ·),later.2+8)

theorem emit (rest word tape : Bits) :
    collect rest (word.map Event.emit) tape = (some (word++rest),4+8*word.length) := by
  induction word with
  | nil => simp [collect]
  | cons bit word ih =>
    simp only [List.map_cons,collect,ih,Option.map_some,List.cons_append,List.length_cons]
    congr 1

theorem requests (rest word bits tape : Bits) :
    let events := bits.map Event.request ++ word.map Event.emit
    (collect rest events tape).1 =
      (if bits.length ≤ tape.length then some (word++rest) else none) ∧
    (collect rest events tape).2 ≤ 8*(events.length+1) := by
  induction bits generalizing tape with
  | nil =>
    simp only [List.map_nil,List.nil_append,emit,List.length_nil,Nat.zero_le,ite_true,List.length_map]
    exact ⟨trivial,by omega⟩
  | cons bit bits ih =>
    cases tape with
    | nil =>
      simp only [List.map_cons,List.cons_append,collect,List.length_nil,List.length_cons]
      exact ⟨rfl,by omega⟩
    | cons x tape =>
      obtain ⟨eq,paid⟩ := ih tape
      simp only [List.map_cons,List.cons_append,collect,List.length_cons,Nat.succ_le_succ_iff]
      exact ⟨eq,by omega⟩

end DirectedFlowCutGap.EmittedFamilyGuard
