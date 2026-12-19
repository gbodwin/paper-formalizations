import DirectedFlowCutGap.CompactFairWord
import DirectedFlowCutGap.CompactBinaryGuarantee

/-! Run the binary request, acquire the entire word through a bit
primitive and use it in the solver. The transcript keeps the generated
bits so the suffix and the actual work can be specified jointly. -/
namespace DirectedFlowCutGap.CompactFreshBits
open BinaryArithmetic (Bits value)
open CompactTapeRequest (request)
open CompactBinarySolver (length charge)
open CompactFairWord (coin)
open BinaryRandomWord (Output word instructionBound)
open PhysicalCoverAccess (Read)
open EncodedSolverBits (fairTape)
open FiniteAmplification (probability)

structure Report where
  tape : Bits
  frame : Option Bits
  work : ℕ

abbrev Solver := Bits → Bits → Bits → Read Bits

def finish (solve : Solver) (s k : Bits) (ask : Bits × ℕ) (r : Output ask.1) : Report :=
  let z := solve s k r.bits
  ⟨r.bits,z.1,ask.2+r.steps+z.2+8⟩

def run {M : Type → Type} [Monad M] (bit : M Bool) (solve : Solver) (s k : Bits) : M Report :=
  let ask := request s k
  finish solve s k ask <$> word bit ask.1

def vertex {M : Type → Type} [Monad M] (bit : M Bool) :=
  run bit CompactBinarySolver.vertex
def edge {M : Type → Type} [Monad M] (bit : M Bool) :=
  run bit CompactBinarySolver.edge

theorem tape_law (solve : Solver) (s k : Bits) :
    (run coin solve s k).map Report.tape = fairTape (length s k) := by
  change ((word coin (request s k).1).map (finish solve s k (request s k))).map _ = _
  rw [PMF.map_comp]
  exact CompactFairWord.law (request s k).1

theorem support (solve : Solver) (s k : Bits) {r : Report}
    (mem : r ∈ (run coin solve s k).support) :
    r.tape.length = length s k ∧ r.frame = (solve s k r.tape).1 ∧
    r.work ≤ charge s k (solve s k r.tape) + instructionBound (request s k).1 + 8 := by
  change r ∈ ((word coin (request s k).1).map (finish solve s k (request s k))).support at mem
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
  refine ⟨a.length_eq,rfl,?_⟩
  dsimp only [finish,charge]
  have := a.steps_le
  omega

theorem event (solve : Solver) (s k : Bits) (bad : Bits → Option Bits → Prop) :
    probability (run coin solve s k) (fun r => bad r.tape r.frame) =
      probability (fairTape (length s k)) (fun t => bad t (solve s k t).1) := by
  rw [← tape_law solve]
  change probability ((word coin (request s k).1).map (finish solve s k (request s k))) _ =
    probability (((word coin (request s k).1).map (finish solve s k (request s k))).map _) _
  rw [PMF.map_comp]
  unfold probability
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  rfl

end DirectedFlowCutGap.CompactFreshBits
