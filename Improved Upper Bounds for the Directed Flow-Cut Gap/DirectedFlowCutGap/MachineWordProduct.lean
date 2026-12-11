import DirectedFlowCutGap.MachineCanonicalWordArithmetic

/-! Accumulate a product of positive words, using one addressed product
per input and a width bound from the total product. -/
namespace DirectedFlowCutGap.MachineWordProduct

open BinaryArithmetic (Bits value canonical_values)
open MachineCanonicalWordArithmetic (product product_spec productBudget productBudget_mono)

def fold (initial : Bits) : List Bits → Bits × ℕ
  | [] => (initial,0)
  | word::tail =>
    let next := product initial word
    let reached := fold next.1 tail
    (reached.1,next.2+reached.2+2)

private theorem product_value (left right : Bits) : value (product left right).1 = value left*value right := by
  rw [(product_spec left right).1,(canonical_values left right).2.1]

theorem fold_value (initial : Bits) (words : List Bits) :
    value (fold initial words).1 = value initial*(words.map value).prod := by
  induction words generalizing initial with
  | nil => simp [fold]
  | cons word tail ih =>
    simp only [fold,List.map_cons,List.prod_cons,ih,product_value,Nat.mul_assoc]

theorem fold_canonical (initial : Bits) (words : List Bits) (canonical : initial.length = (value initial).size) :
    (fold initial words).1.length = (value (fold initial words).1).size := by
  induction words generalizing initial with
  | nil => exact canonical
  | cons word tail ih =>
    simp only [fold]
    have size : (product initial word).1.length = (value initial*value word).size :=
      (congrArg List.length (product_spec initial word).1).trans (canonical_values initial word).2.2.2
    exact ih (product initial word).1 (size.trans (congrArg Nat.size (product_value initial word).symm))

def budget (count width : ℕ) : ℕ := count*(productBudget (2*width)+2)

theorem fold_paid {width : ℕ} (initial : Bits) (words : List Bits) (initialFits : initial.length ≤ width)
    (wordFits : ∀ word ∈ words, 0 < value word ∧ word.length ≤ width)
    (totalFits : value initial*(words.map value).prod < 2^width) :
    (fold initial words).2 ≤ budget words.length width := by
  induction words generalizing initial with
  | nil => simp [fold,budget]
  | cons word tail ih =>
    let next := product initial word
    have wordRoom := (wordFits word List.mem_cons_self).2
    have other (v : Bits) (listed : v ∈ tail) := wordFits v (List.mem_cons_of_mem _ listed)
    have positive : 0 < (tail.map value).prod := by
      apply List.prod_pos
      intro v seen
      obtain ⟨bits,member,rfl⟩ := List.mem_map.mp seen
      exact (other bits member).1
    have nextTotal : value next.1*(tail.map value).prod < 2^width := by
      change value (product initial word).1*(tail.map value).prod < _
      rw [product_value,Nat.mul_assoc]
      exact totalFits
    have nextFits : next.1.length ≤ width := by
      have enough : value next.1 ≤ value next.1*(tail.map value).prod :=
        Nat.le_mul_of_pos_right _ positive
      change (product initial word).1.length ≤ _
      rw [(product_spec initial word).1,(canonical_values initial word).2.2.2]
      apply Nat.size_le.mpr
      have limited := enough.trans_lt nextTotal
      change value (product initial word).1 < 2^width at limited
      rwa [product_value] at limited
    have first : next.2 ≤ productBudget (2*width) :=
      (product_spec initial word).2.trans (productBudget_mono (by omega))
    have rest := ih next.1 nextFits other nextTotal
    change next.2+(fold next.1 tail).2+2 ≤ _
    simp only [budget,List.length_cons,Nat.add_mul,Nat.one_mul] at rest ⊢
    omega

theorem product_envelope {width : ℕ} (words : List Bits) (fits : ∀ word ∈ words, word.length ≤ width) :
    (words.map value).prod < 2^(words.length*width+1) := by
  have bound : (words.map value).prod ≤ 2^(words.length*width) := by
    induction words with
    | nil => simp
    | cons word tail ih =>
      have tailFits (x : Bits) (member : x ∈ tail) := fits x (List.mem_cons_of_mem _ member)
      have headFits := (BinaryArithmetic.value_lt word).le.trans
        (Nat.pow_le_pow_right (by decide) (fits word List.mem_cons_self))
      simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.pow_add]
      exact (Nat.mul_le_mul headFits (ih tailFits)).trans_eq (Nat.mul_comm _ _)
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end DirectedFlowCutGap.MachineWordProduct
