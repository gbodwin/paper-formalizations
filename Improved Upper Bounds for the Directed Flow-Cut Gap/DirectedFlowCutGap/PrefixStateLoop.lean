import DirectedFlowCutGap.PrefixStateStore
import DirectedFlowCutGap.CompactPrefixLoop

/-! At a retry boundary the only data used to recover the counter
and the input for the next probe are a two-slot addressed store.
The extra counter describes the work of this store alone. -/
namespace DirectedFlowCutGap.PrefixStateLoop
open BinaryArithmetic (Bits value isZero predecessor isZero_spec predecessor_spec)
open CompactPrefixLoop (Probe extend)
open CompactFreshBits (Report)
open PrefixStateStore (save restore stored loaded)
open BinaryPayloadStore (Store)

structure Trace where
  report : Report
  storage : ℕ

theorem reload (fuel seen : Bits) :
    (restore (save fuel seen).1).1 = (fuel,seen) := by rw [stored,loaded]

variable {M : Type → Type} [Monad M]

def drive (bit : M Bool) (probe : Probe) (state : Store × ℕ) (spent storage : ℕ) :
    M Trace :=
  let got := restore state.1
  let fuel := got.1.1
  let seen := got.1.2
  let bill := storage + (state.2 + got.2) + 8
  let z := probe seen
  match z.1 with
  | some frame => pure ⟨⟨seen,some frame,spent+z.2+4⟩,bill⟩
  | none =>
    let empty := isZero fuel
    if zero : empty.1 = true then
      pure ⟨⟨seen,none,spent+z.2+empty.2+8⟩,bill⟩
    else do
      let p := predecessor fuel
      let b ← bit
      let next := extend b seen
      drive bit probe (save p.1 next.1) (spent+z.2+empty.2+p.2+next.2+16) bill
termination_by value (restore state.1).1.1
decreasing_by
  have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
  simp only [reload]
  change value (predecessor fuel).1 < value fuel
  rw [(predecessor_spec fuel).1]
  exact Nat.sub_lt pos (by decide : 0 < 1)

def run (bit : M Bool) (probe : Probe) (s k : Bits) : M Trace :=
  let a := CompactTapeRequest.request s k
  drive bit probe (save a.1 []) (a.2+4) 0

end DirectedFlowCutGap.PrefixStateLoop
