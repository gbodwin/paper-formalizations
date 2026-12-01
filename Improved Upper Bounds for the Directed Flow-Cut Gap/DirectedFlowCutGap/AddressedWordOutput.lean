import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Observe the literal output of a terminal addressed program. The
readback uses emitted events and the machine's actual unread tape. -/
namespace DirectedFlowCutGap.AddressedWordOutput

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open PhysicalCoverAccess (Read)

private def emitted : List Event → Bits
  | [] => []
  | .request _ :: more => emitted more
  | .emit bit :: more => bit :: emitted more

private theorem emitted_trace (requested result : Bits) :
    emitted (requested.map Event.request++result.map Event.emit) = result := by
  induction requested with
  | nil =>
    induction result with
    | nil => rfl
    | cons bit more ih =>
      simp only [List.map_nil,List.nil_append,List.map_cons,emitted,List.cons.injEq,true_and] at ih ⊢
      exact ih
  | cons _ _ ih => exact ih

def observe {slots : ℕ} (program : Program slots) (initial : BitState slots) (haltAt : Fin slots)
    (gas : ℕ) : Read (Bits × Bits) :=
  match AddressedExecutionReadback.execute program gas initial with
  | none => (none,4)
  | some seen =>
    let out := if seen.state.pc = haltAt then some (emitted seen.events,seen.state.source) else none
    (out,seen.operations+4*seen.events.length+8)

def budget {R : Type*} [Semiring R] (slots gas input output : R) : R :=
  (slots+144)*gas*(2+2*gas)^2+(slots+144)*(2+gas)*(gas+1)+8*(input+output)+8*(gas+1)+8

open Polynomial in
theorem budget_eval (slots gas input output : Polynomial ℕ) (x : ℕ) :
    (budget slots gas input output).eval x = budget (slots.eval x) (gas.eval x) (input.eval x) (output.eval x) := by
  simp only [budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem observe_spec {slots t gas charge inputCap outputCap : ℕ} {program : Program slots}
    {initial out : BitState slots} {haltAt : Fin slots} {requested output suffix : Bits}
    (run : Run program t charge initial (requested.map Event.request++output.map Event.emit) out)
    (terminal : (attempt program out).result = none) (atEnd : out.pc = haltAt) (tape : out.source = suffix)
    (paid : charge+(attempt program out).operations ≤ completeBound slots 1 0 t)
    (enough : t ≤ gas) (input : requested.length ≤ inputCap) (outputWidth : output.length ≤ outputCap) :
    let result := observe program initial haltAt gas
    result.1 = some (output,suffix) ∧ result.2 ≤ budget slots gas inputCap outputCap := by
  have seen := AddressedExecutionReadback.execute_exact run terminal gas enough
  simp only [observe,seen,atEnd,ite_true,emitted_trace,tape,true_and,List.length_append,List.length_map]
  let stop := (attempt program out).operations
  let bytes := requested.length+output.length
  change charge+stop+4*bytes+8*(t+1)+4*bytes+8 ≤ _
  calc
    _ = charge+stop+8*bytes+8*(t+1)+8 := by ring
    _ ≤ completeBound slots 1 0 t+8*bytes+8*(t+1)+8 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right paid _) _) _
    _ ≤ _ := by
      simp only [budget,completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
      rw [show slots+16+128 = slots+144 by omega,show 1+2*t+1 = 2+2*t by omega,
        show 1+t+1 = 2+t by omega]
      unfold bytes
      gcongr

end DirectedFlowCutGap.AddressedWordOutput
