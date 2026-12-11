import DirectedFlowCutGap.MachineCanonicalWordArithmetic

/-! Retain the initial and all reached prefix words, using one addressed
addition per input word. -/
namespace DirectedFlowCutGap.MachinePrefixSum

open BinaryArithmetic (Bits value canonical_values)
open MachineCanonicalWordArithmetic (sum sum_spec sumBudget sumBudget_mono)

def scan (prefixWord : Bits) : List Bits → List Bits × ℕ
  | [] => ([prefixWord],0)
  | word::tail =>
    let next := sum prefixWord word
    let rest := scan next.1 tail
    (prefixWord::rest.1,next.2+rest.2+2)

private theorem sum_value (left right : Bits) : value (sum left right).1 = value left+value right := by
  rw [(sum_spec left right).1,(canonical_values left right).1]

theorem scan_value (initial : Bits) (words : List Bits) :
    (scan initial words).1.map value = List.scanl (·+·) (value initial) (words.map value) := by
  induction words generalizing initial with
  | nil => rfl
  | cons a tail ih =>
    simp only [scan,List.map_cons,List.scanl_cons,ih,sum_value]

theorem scan_length (initial : Bits) (words : List Bits) :
    (scan initial words).1.length = words.length+1 := by
  induction words generalizing initial with
  | nil => rfl
  | cons a tail ih => simp only [scan,List.length_cons,ih]

def budget (count width : ℕ) : ℕ := count*(sumBudget (2*width)+2)

private theorem next_total {width : ℕ} (initial word : Bits) (tail : List Bits)
    (fits : value initial+((word::tail).map value).sum < 2^width) :
    value (sum initial word).1+(tail.map value).sum < 2^width := by
  rw [sum_value,Nat.add_assoc]
  exact fits

private theorem next_fits {width : ℕ} (initial word : Bits) (tail : List Bits)
    (fits : value initial+((word::tail).map value).sum < 2^width) :
    (sum initial word).1.length ≤ width := by
  have next := next_total initial word tail fits
  rw [sum_value] at next
  rw [(sum_spec initial word).1,(canonical_values initial word).2.2.1]
  exact Nat.size_le.mpr ((Nat.le_add_right (value initial+value word) (tail.map value).sum).trans_lt next)

theorem scan_fits {width : ℕ} (initial : Bits) (words : List Bits) (initialFits : initial.length ≤ width)
    (totalFits : value initial+(words.map value).sum < 2^width) :
    ∀ word ∈ (scan initial words).1, word.length ≤ width := by
  induction words generalizing initial with
  | nil => simpa only [scan,List.mem_singleton,forall_eq]
  | cons a tail ih =>
    intro word seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact initialFits
    · exact ih (sum initial a).1 (next_fits initial a tail totalFits) (next_total initial a tail totalFits) word later

theorem scan_paid {width : ℕ} (initial : Bits) (words : List Bits) (initialFits : initial.length ≤ width)
    (inputFits : ∀ word ∈ words, word.length ≤ width) (totalFits : value initial+(words.map value).sum < 2^width) :
    (scan initial words).2 ≤ budget words.length width := by
  induction words generalizing initial with
  | nil => simp [scan,budget]
  | cons a tail ih =>
    let next := sum initial a
    have currentFits := inputFits a List.mem_cons_self
    have tailFits (word : Bits) (member : word ∈ tail) := inputFits word (List.mem_cons_of_mem _ member)
    have addition : next.2 ≤ sumBudget (2*width) :=
      (sum_spec initial a).2.trans (sumBudget_mono (by omega))
    have rest := ih next.1 (next_fits initial a tail totalFits) tailFits (next_total initial a tail totalFits)
    change next.2+(scan next.1 tail).2+2 ≤ _
    simp only [budget,List.length_cons,Nat.add_mul,Nat.one_mul] at rest ⊢
    omega

end DirectedFlowCutGap.MachinePrefixSum
