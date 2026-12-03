import DirectedFlowCutGap.RationalComputedPotential
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Form the common denominator with explicit binary multiplications.
The measured multiplication bound depends on the stored word widths. -/
namespace DirectedFlowCutGap.MeasuredPotentialPeriod

open scoped BigOperators
open BinaryArithmetic
open RationalEdgeThresholds (Weights)
variable {n : Nat}

private def product : List Bits → Bits × Nat
  | [] => ([true],1)
  | word::tail =>
    let previous := product tail
    let combined := mulCanonical word previous.1
    (combined.1,previous.2+combined.2+4)

private theorem value_product (words : List Bits) :
    value (product words).1 = (words.map value).prod := by
  induction words with
  | nil => decide
  | cons x xs ih =>
    simp only [product,List.map_cons,List.prod_cons,(canonical_values x (product xs).1).2.1, ih]

private theorem product_value_bound (words : List Bits) :
    (words.map value).prod ≤ 2^((words.map List.length).sum) := by
  induction words with
  | nil => decide
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul (value_lt x).le ih

private theorem product_width (words : List Bits) :
    (product words).1.length ≤ (words.map List.length).sum+1 := by
  cases words with
  | nil => decide
  | cons x xs =>
    have pow := product_value_bound (x::xs)
    have width : (value (product (x::xs)).1).size ≤ ((x::xs).map List.length).sum+1 := by
      apply Nat.size_le.mpr
      rw [value_product]
      exact pow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    simpa only [product,(canonical_values x (product xs).1).2.1,
      (canonical_values x (product xs).1).2.2.2] using width

private theorem product_paid (words : List Bits) (H : Nat) (width : (words.map List.length).sum ≤ H) :
    (product words).2 ≤ (words.length+1)*(512*(H+2)^2+4) := by
  induction words with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at width
    have shorter : (xs.map List.length).sum ≤ H := by omega
    have packed : (product xs).1.length ≤ H+1 := (product_width xs).trans (Nat.add_le_add_right shorter 1)
    have thisWord : x.length ≤ H+1 := by omega
    have mulCost : (mulCanonical x (product xs).1).2 ≤ 512*(H+2)^2 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using (canonical_charges thisWord packed).2
    have rest := ih shorter
    let B := 512*(H+2)^2+4
    change (product xs).2+(mulCanonical x (product xs).1).2+4 ≤
      (xs.length+1+1)*B
    have step : (xs.length+1+1)*B = (xs.length+1)*B+B := by
      rw [Nat.add_mul,Nat.one_mul]
    rw [step]
    dsimp only [B]
    omega

private def words (w : Weights n) : List Bits :=
  (RetainedTapeInput.allPairs n).map (fun e => w[e.1.val][e.2.val].den)

def evaluate (w : Weights n) : Bits × Nat := product (words w)

private theorem allPairs_set (n : Nat) :
    (RetainedTapeInput.allPairs n).toFinset = (Finset.univ : Finset (Fin n × Fin n)) := by
  ext e
  simp

theorem evaluate_value (w : Weights n) :
    value (evaluate w).1 = RationalComputedPotential.period w := by
  unfold evaluate
  rw [value_product]
  simp only [words,List.map_map,Function.comp_def]
  rw [← List.prod_toFinset _ (RetainedTapeInput.allPairs_nodup n),allPairs_set]
  rfl

private theorem words_length (w : Weights n) : (words w).length = n*n := by
  simp only [words,List.length_map]
  rw [← List.toFinset_card_of_nodup (RetainedTapeInput.allPairs_nodup n),allPairs_set]
  simp

/-- Multiply the original row-major denominator words in their stored order. -/
def evaluateFlat (w : Vector BinaryRational.Fraction (n*n)) : Bits × Nat :=
  product (w.toList.map BinaryRational.Fraction.den)

private theorem words_flatten (w : Weights n) : w.flatten.toList.map BinaryRational.Fraction.den = words w := by
  apply List.ext_getElem
  · simp only [List.length_map,Vector.length_toList,words_length]
  · intro i flatSize wordsSize
    simp only [List.getElem_map,Vector.getElem_toList,words,RetainedTapeInput.allPairs,List.getElem_ofFn]
    rw [Vector.getElem_flatten]
    rfl

theorem evaluateFlat_eq (w : Weights n) : evaluateFlat w.flatten = evaluate w := by
  simp only [evaluateFlat,evaluate,words_flatten]

private theorem words_width {source : Bits} {A : BinaryFractionalWalkOracle.Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ((words w).map List.length).sum ≤ source.length^3 := by
  obtain ⟨dimension,width⟩ := MeasuredRescaleWire.unpack_fields parsed
  have every : ∀ b ∈ words w, b.length ≤ source.length := by
    intro b listed
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp listed
    exact (width e.1 e.2).2
  have summed (xs : List Bits) (fits : ∀ b ∈ xs, b.length ≤ source.length) :
      (xs.map List.length).sum ≤ xs.length*source.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      have head := fits b List.mem_cons_self
      have tail := ih (fun c member => fits c (List.mem_cons_of_mem _ member))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have bound := summed (words w) every
  apply bound.trans
  rw [words_length,show source.length^3 = source.length*source.length*source.length by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul dimension dimension)

theorem evaluate_width {source : Bits} {A : BinaryFractionalWalkOracle.Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (evaluate w).1.length ≤ source.length^3+1 :=
  (product_width _).trans (Nat.add_le_add_right (words_width parsed) 1)

theorem evaluate_paid {source : Bits} {A : BinaryFractionalWalkOracle.Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (evaluate w).2 ≤ (source.length^2+1)*(512*(source.length^3+2)^2+4) := by
  have dimension := (MeasuredRescaleWire.unpack_fields parsed).1
  apply (product_paid _ _ (words_width parsed)).trans
  rw [words_length,show source.length^2 = source.length*source.length by ring]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul dimension dimension) 1)

end DirectedFlowCutGap.MeasuredPotentialPeriod
