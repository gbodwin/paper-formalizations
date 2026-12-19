import DirectedFlowCutGap.FamilyInputProgram
import DirectedFlowCutGap.WordFamilySize

/-! Linear source construction for the self-delimited family. The tape
can be attached as a tail without inspection or copying. -/
namespace DirectedFlowCutGap.FamilyInputEncoding
open BinaryArithmetic
open FamilyInputProgram (bits encode steps)
open StoredFamilyPolynomial (size)

def word (rest : Bits) : Bits → Bits × ℕ
  | [] => (false::rest,4)
  | b::xs =>
    let tail := word rest xs
    (true::b::tail.1,tail.2+8)

def write (tape : Bits) : List Bits → Bits × ℕ
  | [] => (false::tape,4)
  | x::xs =>
    let rest := write tape xs
    let item := word rest.1 x
    (true::item.1,rest.2+item.2+4)

theorem word_spec (rest xs : Bits) :
    (word rest xs).1 = SelfDelimitedWordProgram.encode xs ++ rest ∧
    (word rest xs).2 = 8*xs.length+4 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    simp only [word,SelfDelimitedWordProgram.encode,ih.1,ih.2,List.cons_append,List.length_cons]
    constructor <;> first | rfl | trivial

theorem write_spec (tape : Bits) (xs : List Bits) :
    (write tape xs).1 = encode xs ++ tape ∧ (write tape xs).2 = 8*size xs+4 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [write,encode,(word_spec ..).1,(word_spec ..).2,ih.1,ih.2,List.cons_append,
      List.append_assoc,size,List.length_cons,List.map_cons,List.sum_cons]
    constructor <;> first | rfl | trivial | omega

theorem length (xs : List Bits) : (encode xs).length = 2*size xs+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encode,List.length_cons,List.length_append,SelfDelimitedWordProgram.encode_length,ih,
      size,List.map_cons,List.sum_cons]
    omega

theorem digits (xs : List Bits) : bits xs = (xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bits,ih]

theorem resources (xs : List Bits) :
    steps xs+4 ≤ 7*(encode xs).length+8 ∧ xs.length ≤ (encode xs).length := by
  rw [steps,digits,length,size]
  omega

end DirectedFlowCutGap.FamilyInputEncoding
