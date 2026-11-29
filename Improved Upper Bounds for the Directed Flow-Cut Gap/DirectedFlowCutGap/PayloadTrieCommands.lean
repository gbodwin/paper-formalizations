import DirectedFlowCutGap.PayloadTrieCopyProgram

/-! A finite memory script can copy an existing word or store a supplied
word. Both operations have the same logical reservation boundary. -/
namespace DirectedFlowCutGap.PayloadTrieCommands

open BinaryArithmetic
open BinaryPayloadTrie (Store)

inductive Command where
  | copy (source address : Bits)
  | write (address payload : Bits)

def Command.destination : Command → Bits
  | .copy _ address => address
  | .write address _ => address

def Command.steps (limit : Bits) : Command → ℕ
  | .copy source address => PayloadTrieCopyProgram.stepBudget source address limit
  | .write address _ => PayloadTrieCopyProgram.writeStepBudget address limit

def step (s : Store) : Command → Option Store
  | .copy source address => (BinaryPayloadTrieBlockMove.run source address s 1).1
  | .write address payload => (BinaryPayloadTrie.write s address payload).1

def referenceStep (s : BinaryPayloadStore.Store) : Command → Option BinaryPayloadStore.Store
  | .copy source address => (BinaryPayloadBlockMove.run source address s 1).1
  | .write address payload => (BinaryPayloadStore.write s address payload).1

def run : List Command → Store → Option Store
  | [],s => some s
  | command::rest,s => (step s command).bind (run rest)

def referenceRun : List Command → BinaryPayloadStore.Store → Option BinaryPayloadStore.Store
  | [],s => some s
  | command::rest,s => (referenceStep s command).bind (referenceRun rest)

theorem step_refines {s : Store} {legacy : BinaryPayloadStore.Store} (related : s.Represents legacy)
    (command : Command) : Option.Rel Store.Represents (step s command) (referenceStep legacy command) := by
  cases command with
  | copy source address => exact BinaryPayloadTrieBlockMove.run_refines source address 1 related
  | write address payload => exact BinaryPayloadTrie.write_refines related address payload

theorem run_refines {s : Store} {legacy : BinaryPayloadStore.Store} (related : s.Represents legacy)
    (commands : List Command) : Option.Rel Store.Represents (run commands s) (referenceRun commands legacy) := by
  induction commands generalizing s legacy with
  | nil => exact .some related
  | cons command rest ih =>
    rw [run,referenceRun]
    have agreement := step_refines related command
    generalize step s command = actual at agreement ⊢
    generalize referenceStep legacy command = expected at agreement ⊢
    cases agreement with
    | none => exact .none
    | some relatedNext => exact ih relatedNext

theorem same_extent {s next : Store} {command : Command} (done : step s command = some next) :
    next.next = s.next := by
  cases command with
  | write address payload =>
    change (BinaryPayloadTrie.write s address payload).1 = some next at done
    rw [BinaryPayloadTrie.write_value] at done
    by_cases inside : value address < value s.next
    · rw [ite_eq_left inside] at done
      have same := congrArg Store.next (Option.some.inj done).symm
      exact same
    · simp [inside] at done
  | copy source address =>
    change (BinaryPayloadTrieBlockMove.run source address s 1).1 = some next at done
    rw [BinaryPayloadTrieBlockMove.run] at done
    dsimp only at done
    cases loaded : (BinaryPayloadTrie.read s source).1 with
    | none => simp [loaded] at done
    | some word =>
      rw [loaded] at done
      dsimp only at done
      rw [BinaryPayloadTrie.write_value] at done
      by_cases inside : value address < value s.next
      · rw [ite_eq_left inside] at done
        simp only [BinaryPayloadTrieBlockMove.run,Option.some.injEq] at done
        have same := congrArg Store.next done.symm
        exact same
      · simp [inside] at done

end DirectedFlowCutGap.PayloadTrieCommands
