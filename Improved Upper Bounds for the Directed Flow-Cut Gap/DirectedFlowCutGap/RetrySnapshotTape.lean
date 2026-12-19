import DirectedFlowCutGap.RetrySnapshots
import DirectedFlowCutGap.PhysicalPrefixHistory

/-! A single replay from the consumed bits reconstructs the sizes of all
intermediate snapshots in every transfer. No future random bits needed. -/
namespace DirectedFlowCutGap.RetrySnapshotTape
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero_spec)
open CompactPrefixLoop (Probe extend extend_spec)
open PhysicalPrefixHistory (History)
open RetrySnapshots (measure measured bound)

def replay (fuel seen : Bits) : Bits → Option (List ℕ)
  | [] => (measure fuel seen).map (fun v => [v])
  | b :: bs => do
    let v ← measure fuel seen
    let rest ← replay (predecessor fuel).1 (extend b seen).1 bs
    return v :: rest

theorem reconstruct {probe : Probe} {fuel seen tape : Bits} {frame : Option Bits}
    {count cells bits copying fee N W : ℕ}
    (hist : History probe fuel seen tape frame count cells bits copying fee)
    (small : seen.length + value fuel ≤ N) (wide : fuel.length ≤ W) :
    ∃ suffix rows, tape = seen ++ suffix ∧ replay fuel seen suffix = some rows ∧
      rows.length = count ∧ count ≤ value fuel+1 ∧ rows.sum ≤ count*bound (W+N) := by
  induction hist with
  | @last fuel seen _ _ _ _ _ =>
    obtain ⟨v,e,h⟩ := measured fuel seen (show fuel.length+seen.length ≤ W+N by omega)
    refine ⟨[],[v],by simp,by simp [replay,e],rfl,by omega,?_⟩
    simpa using h
  | @step fuel seen tape frame b _ _ _ count _ _ _ _ _ _ more _ ih =>
    obtain ⟨v,e,h⟩ := measured fuel seen (show fuel.length+seen.length ≤ W+N by omega)
    have pos := Nat.pos_of_ne_zero (fun eq => more ((isZero_spec fuel).1.mpr eq))
    have pred := (predecessor_spec fuel).1
    have pw := (ImmutableReferenceSimulation.predecessor_width fuel).trans wide
    have len : (extend b seen).1.length = seen.length+1 := by
      rw [(extend_spec _ _).1,List.length_append,List.length_cons,List.length_nil]
    obtain ⟨suffix,rows,t,done,n,le,cap⟩ := ih (by omega) pw
    refine ⟨b::suffix,v::rows,?_,?_,?_,by omega,?_⟩
    · rw [t,(extend_spec _ _).1,List.append_assoc,List.singleton_append]
    · simp [replay,e,done]
    · rw [List.length_cons,n]
    · rw [List.sum_cons,Nat.add_mul,one_mul]
      omega

end DirectedFlowCutGap.RetrySnapshotTape
