import DirectedFlowCutGap.BitProgramTable
import DirectedFlowCutGap.CheckedCompactionLayout
import DirectedFlowCutGap.EncodedVertexInput
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Decode every dispatch opcode from bits. Labels are self-delimiting and
are checked against the actual slot count. Each read preserves its suffix. -/
namespace DirectedFlowCutGap.InstructionBitCodec

open BinaryArithmetic (Bits)
open DispatchCore
open PhysicalCoverAccess (Read)

private def writeRegister : Register → Bits → Bits
  | .r0, rest => false :: false :: rest
  | .r1, rest => false :: true :: rest
  | .r2, rest => true :: false :: rest
  | .r3, rest => true :: true :: rest

private def readRegister : Bits → Read (Register × Bits)
  | false :: false :: rest => (some (.r0, rest), 4)
  | false :: true :: rest => (some (.r1, rest), 4)
  | true :: false :: rest => (some (.r2, rest), 4)
  | true :: true :: rest => (some (.r3, rest), 4)
  | _ => (none, 4)

private theorem readRegister_exact (r : Register) (rest : Bits) :
    readRegister (writeRegister r rest) = (some (r, rest), 4) := by
  cases r <;> rfl

private def readField {A B : Type} (reader : Bits → Read (A × Bits)) (source : Bits)
    (next : A → Bits → Read B) : Read B :=
  Read.bind (reader source) fun (field, rest) => next field rest

private theorem readField_bound {A B : Type} (reader : Bits → Read (A × Bits)) (source : Bits)
    (next : A → Bits → Read B) {first later : Nat} (before : (reader source).2 ≤ first)
    (after : ∀ field rest, (next field rest).2 ≤ later) :
    (readField reader source next).2 ≤ first + later :=
  Read.bind_bound before (fun ⟨field, rest⟩ _ => after field rest)

private theorem readRegister_work (source : Bits) : (readRegister source).2 ≤ 4 := by
  unfold readRegister
  split <;> exact le_rfl

private def writeRecipe : Recipe → Bits → Bits
  | .nil, rest => false :: false :: rest
  | .flag bit, rest => false :: true :: bit :: rest
  | .pair a b, rest => true :: false :: writeRegister a (writeRegister b rest)

private def readRecipe : Bits → Read (Recipe × Bits)
  | false :: false :: rest => (some (.nil, rest), 4)
  | false :: true :: bit :: rest => (some (.flag bit, rest), 6)
  | true :: false :: rest =>
    readField readRegister rest fun a next =>
      readField readRegister next fun b final => (some (.pair a b, final), 4)
  | _ => (none, 6)

private def recipeCharge : Recipe → Nat
  | .nil => 4
  | .flag _ => 6
  | .pair _ _ => 12

private theorem readRecipe_work (source : Bits) : (readRecipe source).2 ≤ 12 := by
  unfold readRecipe
  split
  · change 4 ≤ 12
    decide
  · change 6 ≤ 12
    decide
  · rename_i rest
    change _ ≤ 4 + (4 + 4)
    refine readField_bound _ _ _ (readRegister_work rest) ?_
    intro _ next
    refine readField_bound _ _ _ (readRegister_work next) ?_
    intro _ _
    exact le_rfl
  · decide

private theorem readRecipe_exact (recipe : Recipe) (rest : Bits) :
    readRecipe (writeRecipe recipe rest) = (some (recipe, rest), recipeCharge recipe) := by
  cases recipe <;> simp only [writeRecipe, readRecipe, readField, readRegister_exact, Read.bind, recipeCharge]

private def readWord : Nat → Bits → Read (Bits × Bits)
  | _, false :: rest => (some ([], rest), 2)
  | fuel + 1, true :: bit :: rest =>
    let next := readWord fuel rest
    (next.1.map (fun (word, suffix) => (bit :: word, suffix)), next.2 + 4)
  | _, _ => (none, 2)

private theorem readWord_exact (word rest : Bits) {fuel : Nat} (within : word.length ≤ fuel) :
    readWord fuel (SelfDelimitedWordProgram.encode word ++ rest) = (some (word, rest), 4 * word.length + 2) := by
  induction word generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a as ih =>
    cases fuel with
    | zero => simp at within
    | succ fuel =>
      simp only [List.length_cons] at within
      have remaining : as.length ≤ fuel := by omega
      simp only [SelfDelimitedWordProgram.encode, List.cons_append, readWord, ih remaining, Option.map_some,
        List.length_cons]
      congr 1

private theorem readWord_limits (fuel : Nat) (source : Bits) :
    (readWord fuel source).2 ≤ 4 * fuel + 2 ∧
      ∀ {word rest}, (readWord fuel source).1 = some (word, rest) → word.length ≤ fuel := by
  induction fuel generalizing source with
  | zero =>
    cases source with
    | nil => simp [readWord]
    | cons first rest => cases first <;> simp [readWord]
  | succ fuel ih =>
    cases source with
    | nil => simp [readWord]
    | cons first rest =>
      cases first with
      | false => simp [readWord]
      | true =>
        cases rest with
        | nil => simp [readWord]
        | cons bit next =>
          obtain ⟨paid, width⟩ := ih next
          simp only [readWord]
          refine ⟨by omega, ?_⟩
          intro word rest read
          cases found : (readWord fuel next).1 with
          | none => simp [found] at read
          | some entry =>
            obtain ⟨word', suffix⟩ := entry
            simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
            rw [← read.1, List.length_cons]
            exact Nat.succ_le_succ (width found)

private def writeLabel {slots : Nat} (label : Fin slots) (rest : Bits) : Bits :=
  SelfDelimitedWordProgram.encode label.val.bits ++ rest

private theorem label_width {slots : Nat} (label : Fin slots) : label.val.bits.length ≤ slots.size := by
  simpa only [Nat.size_eq_bits_len] using (Nat.size_le_size label.isLt.le)

private def readLabel (slots : Nat) (source : Bits) : Read (Fin slots × Bits) :=
  readField (readWord slots.size) source fun word rest =>
    let parsed := BinaryNaturalView.decode word
    let checked := CheckedCompactionLayout.lessNatural parsed.1 slots
    let paid := parsed.2 + checked.2 + 2
    if fits : checked.1 = true then
      let bound : parsed.1 < slots := by
        change (CheckedCompactionLayout.lessNatural parsed.1 slots).1 = true at fits
        rw [CheckedCompactionLayout.lessNatural_value] at fits
        exact of_decide_eq_true fits
      (some (⟨parsed.1, bound⟩, rest), paid)
    else (none, paid)

private def labelCharge {slots : Nat} (label : Fin slots) : Nat :=
  4 * label.val.bits.length + 2 + ((BinaryNaturalView.decode label.val.bits).2 +
    (CheckedCompactionLayout.lessNatural label.val slots).2 + 2)

private theorem readLabel_exact {slots : Nat} (label : Fin slots) (rest : Bits) :
    readLabel slots (writeLabel label rest) = (some (label, rest), labelCharge label) := by
  have accepted : (CheckedCompactionLayout.lessNatural label.val slots).1 = true := by
    rw [CheckedCompactionLayout.lessNatural_value, decide_eq_true label.isLt]
  simp only [readLabel, writeLabel, readField, readWord_exact _ _ (label_width label), Read.bind,
    BinaryNaturalView.decode_value, BinaryArithmetic.value_bits, accepted, dite_eq_left, labelCharge]

def labelBudget (width : Nat) : Nat :=
  4 * width + 4 + 16 * (width + 1)^2 + CheckedCompactionLayout.comparisonWork width

private theorem readLabel_work (slots : Nat) (source : Bits) :
    (readLabel slots source).2 ≤ labelBudget slots.size := by
  let later := 16 * (slots.size + 1)^2 + CheckedCompactionLayout.comparisonWork slots.size + 2
  have wordSpec := readWord_limits slots.size source
  unfold readLabel readField
  refine (Read.bind_bound (later := later) wordSpec.1 ?_).trans_eq ?_
  · rintro ⟨word, rest⟩ found
    have width := wordSpec.2 found
    let number := (BinaryNaturalView.decode word).1
    have numberWidth : number.size ≤ slots.size := by
      unfold number
      rw [BinaryNaturalView.decode_value, ← BinaryArithmetic.trim_length]
      exact (BinaryArithmetic.trim_spec word).2.2.1.trans width
    have fit : (max number slots).size ≤ slots.size := by
      by_cases within : number ≤ slots
      · rw [max_eq_right within]
      · simpa only [max_eq_left (le_of_not_ge within)] using numberWidth
    have converted := (BinaryNaturalView.decode_paid word).trans
      (show 16 * (word.length + 1)^2 ≤ 16 * (slots.size + 1)^2 from by gcongr)
    have compare := (CheckedCompactionLayout.lessNatural_work (le_max_left number slots)
      (le_max_right number slots)).trans
        (show CheckedCompactionLayout.comparisonWork (max number slots).size ≤
          CheckedCompactionLayout.comparisonWork slots.size from by
            unfold CheckedCompactionLayout.comparisonWork
            gcongr)
    dsimp only
    split <;> exact Nat.add_le_add_right (Nat.add_le_add converted compare) 2
  · unfold later labelBudget
    omega

private theorem labelCharge_le {slots : Nat} (label : Fin slots) : labelCharge label ≤ labelBudget slots.size := by
  have recorded := readLabel_work slots (writeLabel label [])
  rw [readLabel_exact] at recorded
  exact recorded

def write {slots : Nat} : Instruction slots → Bits → Bits
  | .halt, rest => false :: false :: false :: false :: rest
  | .ret val, rest => true :: false :: false :: false :: writeRegister val rest
  | .request dst next, rest => false :: true :: false :: false :: writeRegister dst (writeLabel next rest)
  | .emit val next, rest => true :: true :: false :: false :: writeRegister val (writeLabel next rest)
  | .move dst val next, rest => false :: false :: true :: false ::
    writeRegister dst (writeRegister val (writeLabel next rest))
  | .make dst data next, rest => true :: false :: true :: false ::
    writeRegister dst (writeRecipe data (writeLabel next rest))
  | .field dst val right next, rest => false :: true :: true :: false ::
    writeRegister dst (writeRegister val (right :: writeLabel next rest))
  | .call entry continuation dst, rest => true :: true :: true :: false ::
    writeLabel entry (writeLabel continuation (writeRegister dst rest))
  | .branch val empty no yes pair, rest => false :: false :: false :: true ::
    writeRegister val (writeLabel empty (writeLabel no (writeLabel yes (writeLabel pair rest))))

private theorem writeRegister_length (r : Register) (rest : Bits) :
    (writeRegister r rest).length = rest.length + 2 := by
  cases r <;> rfl

private theorem writeRecipe_length (data : Recipe) (rest : Bits) :
    (writeRecipe data rest).length ≤ rest.length + 6 := by
  cases data <;> simp only [writeRecipe, List.length_cons, writeRegister_length] <;> omega

private theorem writeLabel_length {slots : Nat} (label : Fin slots) (rest : Bits) :
    (writeLabel label rest).length ≤ rest.length + 2 * slots.size + 1 := by
  have width := label_width label
  simp only [writeLabel, List.length_append, SelfDelimitedWordProgram.encode_length]
  omega

theorem write_length {slots : Nat} (word : Instruction slots) (rest : Bits) :
    (write word rest).length ≤ rest.length + (8 * slots.size + 16) := by
  cases word with
  | move dst val next | request dst next | emit dst next | field dst _ _ next =>
    have address := writeLabel_length next rest
    simp only [write, List.length_cons, writeRegister_length]
    omega
  | make dst data next =>
    have address := writeLabel_length next rest
    have recipe := writeRecipe_length data (writeLabel next rest)
    simp only [write, List.length_cons, writeRegister_length]
    omega
  | branch val empty no yes pair =>
    have fee₄ := writeLabel_length pair rest
    have fee₃ := writeLabel_length yes (writeLabel pair rest)
    have fee₂ := writeLabel_length no (writeLabel yes (writeLabel pair rest))
    have fee₁ := writeLabel_length empty (writeLabel no (writeLabel yes (writeLabel pair rest)))
    simp only [write, List.length_cons, writeRegister_length]
    omega
  | call entry continuation dst =>
    have first := writeLabel_length entry (writeLabel continuation (writeRegister dst rest))
    have next := writeLabel_length continuation (writeRegister dst rest)
    simp only [writeRegister_length] at next
    simp only [write, List.length_cons]
    omega
  | ret =>
    simp only [write, List.length_cons, writeRegister_length]
    omega
  | halt =>
    simp only [write, List.length_cons]
    omega

def read (slots : Nat) (source : Bits) : Read (Instruction slots × Bits) :=
  let label := readLabel slots
  let result : Read (Instruction slots × Bits) := match source with
    | false :: false :: false :: false :: rest => (some (.halt, rest), 0)
    | true :: false :: false :: false :: rest =>
      readField readRegister rest fun val final => (some (.ret val, final), 0)
    | false :: true :: false :: false :: rest =>
      readField readRegister rest fun dst next =>
        readField label next fun pc final => (some (.request dst pc, final), 0)
    | true :: true :: false :: false :: rest =>
      readField readRegister rest fun val next =>
        readField label next fun pc final => (some (.emit val pc, final), 0)
    | false :: false :: true :: false :: rest =>
      readField readRegister rest fun dst next =>
        readField readRegister next fun val rest =>
          readField label rest fun pc final => (some (.move dst val pc, final), 0)
    | true :: false :: true :: false :: rest =>
      readField readRegister rest fun dst next =>
        readField readRecipe next fun data rest =>
          readField label rest fun pc final => (some (.make dst data pc, final), 0)
    | false :: true :: true :: false :: rest =>
      readField readRegister rest fun dst next =>
        readField readRegister next fun val rest => match rest with
          | right :: tail => readField label tail fun pc final => (some (.field dst val right pc, final), 2)
          | [] => (none, 2)
    | true :: true :: true :: false :: rest =>
      readField label rest fun entry next =>
        readField label next fun continuation rest =>
          readField readRegister rest fun dst final => (some (.call entry continuation dst, final), 0)
    | false :: false :: false :: true :: rest =>
      readField readRegister rest fun val rest =>
        readField label rest fun empty rest =>
          readField label rest fun no rest =>
            readField label rest fun yes rest =>
              readField label rest fun pair final => (some (.branch val empty no yes pair, final), 0)
    | _ => (none, 0)
  (result.1, result.2 + 8)

def readBudget (slots : Nat) : Nat := 4 * labelBudget slots.size + 24

/-- The charge is bounded even for invalid opcodes, overlong addresses,
and records cut short in the middle of a field. -/
theorem read_work (slots : Nat) (source : Bits) : (read slots source).2 ≤ readBudget slots := by
  unfold read readBudget
  dsimp only
  suffices applyCap : ∀ paid : Nat, paid ≤ 4 * labelBudget slots.size + 16 →
      paid + 8 ≤ 4 * labelBudget slots.size + 24 by
    apply applyCap
    split
    · omega
    · rename_i rest
      refine Nat.le_trans (m := 4 + 0) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := 4 + (labelBudget slots.size + 0)) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readLabel_work slots next) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := 4 + (labelBudget slots.size + 0)) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readLabel_work slots next) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := 4 + (4 + (labelBudget slots.size + 0))) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readRegister_work next) ?_
      intro _ tail
      refine readField_bound _ _ _ (readLabel_work slots tail) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := 4 + (12 + (labelBudget slots.size + 0))) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readRecipe_work next) ?_
      intro _ tail
      refine readField_bound _ _ _ (readLabel_work slots tail) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := 4 + (4 + (labelBudget slots.size + 2))) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readRegister_work next) ?_
      intro _ tail
      cases tail with
      | nil => exact Nat.le_add_left _ _
      | cons _ tail =>
        refine readField_bound _ _ _ (readLabel_work slots tail) ?_
        intro _ _
        exact le_rfl
    · rename_i rest
      refine Nat.le_trans (m := labelBudget slots.size + (labelBudget slots.size + (4 + 0))) ?_ (by omega)
      refine readField_bound _ _ _ (readLabel_work slots rest) ?_
      intro _ next
      refine readField_bound _ _ _ (readLabel_work slots next) ?_
      intro _ tail
      refine readField_bound _ _ _ (readRegister_work tail) ?_
      intro _ _
      exact le_rfl
    · rename_i rest
      let label := labelBudget slots.size
      refine Nat.le_trans (m := 4 + (label + (label + (label + (label + 0))))) ?_ (by omega)
      refine readField_bound _ _ _ (readRegister_work rest) ?_
      intro _ a
      refine readField_bound _ _ _ (readLabel_work slots a) ?_
      intro _ b
      refine readField_bound _ _ _ (readLabel_work slots b) ?_
      intro _ c
      refine readField_bound _ _ _ (readLabel_work slots c) ?_
      intro _ d
      refine readField_bound _ _ _ (readLabel_work slots d) ?_
      intro _ _
      exact le_rfl
    · omega
  omega

theorem read_spec {slots : Nat} (inst : Instruction slots) (rest : Bits) :
    (read slots (write inst rest)).1 = some (inst, rest) ∧
      (read slots (write inst rest)).2 ≤ readBudget slots := by
  cases inst with
  | move dst val next | request dst next | emit dst next | field dst _ _ next =>
    have fee := labelCharge_le next
    simp only [write, read, readField, readRegister_exact, readLabel_exact, Read.bind, readBudget, true_and]
    omega
  | make dst data next =>
    have fee := labelCharge_le next
    have recipe : recipeCharge data ≤ 12 := by cases data <;> simp [recipeCharge]
    simp only [write, read, readField, readRegister_exact, readRecipe_exact, readLabel_exact, Read.bind,
      readBudget, true_and]
    omega
  | branch val empty no yes pair =>
    have small₁ := labelCharge_le empty
    have small₂ := labelCharge_le no
    have small₃ := labelCharge_le yes
    have small₄ := labelCharge_le pair
    simp only [write, read, readField, readRegister_exact, readLabel_exact, Read.bind, readBudget, true_and]
    omega
  | call entry continuation dst =>
    have smaller := labelCharge_le entry
    have other := labelCharge_le continuation
    simp only [write, read, readField, readRegister_exact, readLabel_exact, Read.bind, readBudget, true_and]
    omega
  | ret | halt =>
    simp only [write, read, readField, readRegister_exact, Read.bind, readBudget, true_and]
    omega

end DirectedFlowCutGap.InstructionBitCodec
