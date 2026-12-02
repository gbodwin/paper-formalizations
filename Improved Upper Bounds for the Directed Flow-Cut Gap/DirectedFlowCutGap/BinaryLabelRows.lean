import DirectedFlowCutGap.BinaryNaturalView
import Mathlib.Data.Vector.Basic

/-! Read a finite certificate of binary labels. Padded zero bits are allowed,
and the supplied rows and label indices are checked before use. -/
namespace DirectedFlowCutGap.BinaryLabelRows

open BinaryArithmetic (Bits value)

private def within (k : Nat) (cap : Bits) (capValue : value cap = k) (word : Bits) : Option (Fin k) × Nat :=
  let comparison := BinaryArithmetic.compare word cap
  if valid : comparison.less = true then
    let read := BinaryNaturalView.decode word
    let position : Fin k := ⟨read.1, by
      change (BinaryNaturalView.decode word).1 < k
      rw [BinaryNaturalView.decode_value, ← capValue]
      exact (BinaryArithmetic.compare_spec word cap).1.mp valid⟩
    (some position, comparison.steps + read.2 + 4)
  else (none, comparison.steps + 3)

private def reference (k : Nat) (word : Bits) : Option (Fin k) :=
  if h : value word < k then some ⟨value word,h⟩ else none

private def wordBudget (width : Nat) : Nat := 16*(width+1)^2+16*(width+1)+4

private theorem within_spec {k width : Nat} (cap word : Bits) (capValue : value cap = k)
    (fitsCap : cap.length ≤ width) (fitsWord : word.length ≤ width) :
    (within k cap capValue word).1 = reference k word ∧
      (within k cap capValue word).2 ≤ wordBudget width := by
  let comparison := BinaryArithmetic.compare word cap
  have expected : comparison.less = true ↔ value word < k := by
    rw [← capValue]
    exact (BinaryArithmetic.compare_spec _ _).1
  have comparePaid : comparison.steps ≤ 16*(width+1) :=
    (BinaryArithmetic.compare_spec _ _).2.2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le fitsWord fitsCap) 1))
  have readPaid : (BinaryNaturalView.decode word).2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.decode_paid word).trans (by gcongr)
  unfold within reference
  dsimp only
  by_cases allowed : value word < k
  · have confirmed : (BinaryArithmetic.compare word cap).less = true := expected.mpr allowed
    simp only [dite_eq_left allowed, dite_eq_left confirmed]
    refine ⟨?_,?_⟩
    · apply congrArg some
      apply Fin.ext
      exact BinaryNaturalView.decode_value word
    · change comparison.steps + (BinaryNaturalView.decode word).2 + 4 ≤ wordBudget width
      unfold wordBudget
      omega
  · have refused : (BinaryArithmetic.compare word cap).less ≠ true := fun yes => allowed (expected.mp yes)
    simp only [dite_eq_right allowed, dite_eq_right refused]
    refine ⟨trivial,?_⟩
    change comparison.steps + 3 ≤ wordBudget width
    unfold wordBudget
    omega

private def rowwise {A : Type} (cell : Bits → Option A × Nat) : List Bits → Option (List A) × Nat
  | [] => (some [],3)
  | word :: rest =>
    let checked := cell word
    match checked.1 with
    | none => (none,checked.2+4)
    | some index =>
      let after := rowwise cell rest
      (after.1.map (index :: ·),checked.2+after.2+4)

private theorem rowwise_spec {A : Type} (cell : Bits → Option A × Nat) (target : Bits → Option A)
    (words : List Bits) (cap : Nat)
    (checked : ∀ word ∈ words, (cell word).1 = target word ∧ (cell word).2 ≤ cap) :
    (rowwise cell words).1 = words.mapM target ∧ (rowwise cell words).2 ≤ words.length*(cap+4)+3 := by
  induction words with
  | nil => simp [rowwise]
  | cons word rest ih =>
    have here := checked word List.mem_cons_self
    have later := ih (fun word found => checked word (List.mem_cons_of_mem _ found))
    unfold rowwise
    dsimp only
    rw [here.1]
    cases h : target word with
    | none =>
      simp only [List.mapM_cons, h, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact ⟨rfl,by omega⟩
    | some i =>
      simp only [List.mapM_cons, h, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [later.1]
      exact ⟨by cases rest.mapM target <;> rfl, by omega⟩

def parse (k : Nat) (words : List Bits) : Option (List (Fin k)) := words.mapM (reference k)

def read (k : Nat) (words : List Bits) : Option (List (Fin k)) × Nat :=
  let cap := BinaryNaturalView.encode k
  let scanned := rowwise (within k cap.1 (BinaryNaturalView.encode_value k)) words
  (scanned.1,cap.2+scanned.2+4)

def budget (count width : Nat) : Nat := 16*(width+1)^2+count*(wordBudget width+4)+7

theorem read_spec (k : Nat) (words : List Bits) {width : Nat} (limit : k.size ≤ width)
    (fit : ∀ word ∈ words, word.length ≤ width) :
    (read k words).1 = parse k words ∧ (read k words).2 ≤ budget words.length width := by
  let cap := BinaryNaturalView.encode k
  have stored : cap.1.length ≤ width := by simpa only [cap, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using limit
  have paid : cap.2 ≤ 16*(width+1)^2 := (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have rows := rowwise_spec (within k cap.1 (BinaryNaturalView.encode_value k)) (reference k) words
    (wordBudget width) (fun word found => within_spec cap.1 word (BinaryNaturalView.encode_value k) stored (fit word found))
  refine ⟨rows.1, ?_⟩
  change cap.2+(rowwise (within k cap.1 (BinaryNaturalView.encode_value k)) words).2+4 ≤ _
  unfold budget
  omega

def encode {k : Nat} (labels : List (Fin k)) : List Bits := labels.map (fun i => i.val.bits)

theorem parse_encode {k : Nat} (labels : List (Fin k)) : parse k (encode labels) = some labels := by
  induction labels with
  | nil => rfl
  | cons i tail ih =>
    have exactIndex : reference k i.val.bits = some i := by
      unfold reference
      rw [BinaryArithmetic.value_bits, dite_eq_left i.isLt]
    change List.mapM (reference k) (i.val.bits :: encode tail) = some (i :: tail)
    rw [List.mapM_cons, exactIndex]
    change (do let rest ← parse k (encode tail); pure (i :: rest)) = _
    rw [ih]
    rfl

end DirectedFlowCutGap.BinaryLabelRows
