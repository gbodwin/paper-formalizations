import DirectedFlowCutGap.PhysicalSourceDispatch
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Paid relocation of instruction labels in the reached parser and solver
blocks of the immutable program. -/
namespace DirectedFlowCutGap.MeasuredProgramLabels

open ImmutableReferenceSimulation (Instruction)

def relocate {before after : Nat} (label : Fin before → Fin after × Nat) :
    Instruction before → Instruction after × Nat
  | .move dst src next =>
    let label := label next
    (.move dst src label.1, label.2 + 4)
  | .make dst recipe next =>
    let label := label next
    (.make dst recipe label.1, label.2 + 4)
  | .branch src nil zero one pair =>
    let nil := label nil
    let zero := label zero
    let one := label one
    let pair := label pair
    (.branch src nil.1 zero.1 one.1 pair.1, nil.2 + zero.2 + one.2 + pair.2 + 4)
  | .field dst src side next =>
    let label := label next
    (.field dst src side label.1, label.2 + 4)
  | .call entry next dst =>
    let entry := label entry
    let next := label next
    (.call entry.1 next.1 dst, entry.2 + next.2 + 4)
  | .ret src => (.ret src, 4)
  | .request dst next =>
    let label := label next
    (.request dst label.1, label.2 + 4)
  | .emit src next =>
    let label := label next
    (.emit src label.1, label.2 + 4)
  | .halt => (.halt, 4)

theorem relocate_value {before after : Nat} (label : Fin before → Fin after × Nat)
    (instruction : Instruction before) :
    (relocate label instruction).1 = ReferenceProgramLabels.instruction (fun q => (label q).1) instruction := by
  cases instruction <;> rfl

theorem relocate_paid {before after : Nat} (label : Fin before → Fin after × Nat)
    (cap : Nat) (fits : ∀ q, (label q).2 ≤ cap) (instruction : Instruction before) :
    (relocate label instruction).2 ≤ 4 * cap + 4 := by
  cases instruction with
  | move dst src next =>
    have fee := fits next
    simp only [relocate]
    omega
  | make dst recipe next =>
    have fee := fits next
    simp only [relocate]
    omega
  | branch src nil zero one pair =>
    have a := fits nil
    have b := fits zero
    have c := fits one
    have d := fits pair
    simp only [relocate]
    omega
  | field dst src side next =>
    have fee := fits next
    simp only [relocate]
    omega
  | call entry next dst =>
    have a := fits entry
    have b := fits next
    simp only [relocate]
    omega
  | ret src => simp [relocate]
  | request dst next =>
    have fee := fits next
    simp only [relocate]
    omega
  | emit src next =>
    have fee := fits next
    simp only [relocate]
    omega
  | halt => simp [relocate]

def parseAddress (pc : Fin 64) : Fin 13384 × Nat :=
  (PhysicalSourceDispatch.parseLabel pc, 1)

def solveAddress (pc : Fin 13320) : Fin 13384 × Nat :=
  let shifted := BinaryNaturalOperations.add 64 pc.val
  (⟨shifted.1, by
    change (BinaryNaturalOperations.add 64 pc.val).1 < 13384
    rw [BinaryNaturalOperations.add_value]
    have valid := pc.isLt
    omega⟩, shifted.2)

theorem solveAddress_value (pc : Fin 13320) :
    (solveAddress pc).1 = PhysicalSourceDispatch.solveLabel pc := by
  apply Fin.ext
  exact BinaryNaturalOperations.add_value 64 pc.val

theorem solveAddress_paid (pc : Fin 13320) :
    (solveAddress pc).2 ≤ BinaryRawRational.budget 14 + 4 := by
  have wide : pc.val.size ≤ 14 := Nat.size_le.mpr (pc.isLt.trans (by decide))
  exact BinaryNaturalOperations.add_paid (by decide) wide

def parser (pc : Fin 64) : Instruction 13384 × Nat :=
  relocate parseAddress (PackingSourceInput.program pc)

def solver (pc : Fin 13320) : Instruction 13384 × Nat :=
  relocate solveAddress (FinalDispatch.program pc)

theorem parser_spec (pc : Fin 64) :
    (parser pc).1 = ReferenceProgramLabels.instruction PhysicalSourceDispatch.parseLabel (PackingSourceInput.program pc) ∧
      (parser pc).2 ≤ 8 := by
  exact ⟨relocate_value parseAddress _, relocate_paid parseAddress 1 (fun _ => le_rfl) _⟩

theorem solver_spec (pc : Fin 13320) :
    (solver pc).1 = ReferenceProgramLabels.instruction PhysicalSourceDispatch.solveLabel (FinalDispatch.program pc) ∧
      (solver pc).2 ≤ 4 * (BinaryRawRational.budget 14 + 4) + 4 := by
  refine ⟨?_, relocate_paid solveAddress _ solveAddress_paid _⟩
  rw [solver, relocate_value]
  have labels : (fun q => (solveAddress q).1) = PhysicalSourceDispatch.solveLabel :=
    funext solveAddress_value
  rw [labels]

end DirectedFlowCutGap.MeasuredProgramLabels
