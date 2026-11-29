import OnlineReachabilityPreservers.SteinerUnaryWeightedStateTableMachine

/-! Bound the stored weighted words through an arbitrary sequence of native cut updates. -/

namespace OnlineReachabilityPreservers

/-- Bounds on the unary key and the four retained binary words of a stored row. -/
def BinaryWeightedPairRow.StoredWidths {n : ℕ} (row : BinaryWeightedPairRow (Fin n))
    (key cost remainder power amount : ℕ) : Prop :=
  row.arc.1.val+row.arc.2.val+2 ≤ key ∧
  ∀ price state, row.paid = some (price,state) →
    price.length ≤ cost ∧ state.remainder.length ≤ remainder ∧ state.power.length ≤ power ∧ state.amount.length ≤ amount

private theorem BinaryWeightedPairRow.StoredWidths.relax {n key cost r p a r' p' a' : ℕ}
    {row : BinaryWeightedPairRow (Fin n)} (widths : row.StoredWidths key cost r p a)
    (rem : r ≤ r') (pow : p ≤ p') (amt : a ≤ a') : row.StoredWidths key cost r' p' a' := by
  refine ⟨widths.1,?_⟩
  intro price state stored
  obtain ⟨cost,shortRem,shortPow,shortAmt⟩ := widths.2 price state stored
  exact ⟨cost,shortRem.trans rem,shortPow.trans pow,shortAmt.trans amt⟩

private theorem chargeWeightedLoadWidthBounds (cost : List Bool) (state : BinaryWeightedLoad) :
    let next := (chargeBinaryWeightedLoadWithWork cost state).1
    next.remainder.length ≤ state.remainder.length+1 ∧ next.power.length ≤ state.power.length+1 ∧
      next.amount.length ≤ state.amount.length+state.power.length+1 := by
  have inc := (addBinaryWordsWithWork_spec state.remainder [] true).2.1
  have sum := (addBinaryWordsWithWork_spec state.amount state.power false).2.1
  simp only [List.length_nil,Nat.add_zero] at inc
  unfold chargeBinaryWeightedLoadWithWork
  dsimp only
  split
  · exact ⟨inc,Nat.le_succ _,sum⟩
  · exact ⟨Nat.zero_le _,le_rfl,sum⟩

private theorem steinerChargeWeightedStateRow_widths {n key cost remainder power amount : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) (widths : row.StoredWidths key cost remainder power amount) :
    (steinerChargeWeightedStateRow cut row).StoredWidths key cost (remainder+1) (power+1) (amount+power+1) := by
  have unchanged := widths.relax (Nat.le_succ _) (Nat.le_succ _) (show amount ≤ amount+power+1 by omega)
  unfold steinerChargeWeightedStateRow
  by_cases selected : row.arc ∈ cut
  · rw [ite_eq_left selected]
    cases paid : row.paid with
    | none => exact unchanged
    | some entry =>
      obtain ⟨price,state⟩ := entry
      let next := (chargeBinaryWeightedLoadWithWork price state).1
      obtain ⟨priceFits,remFits,powFits,amountFits⟩ := widths.2 price state paid
      obtain ⟨rem,pow,amount⟩ := chargeWeightedLoadWidthBounds price state
      change ({row with paid := some (price,next)} : BinaryWeightedPairRow (Fin n)).StoredWidths
        key cost (remainder+1) (power+1) (_+power+1)
      refine ⟨widths.1,?_⟩
      intro other otherState same
      have entry : (price,next) = (other,otherState) := Option.some.inj same
      cases entry
      exact ⟨priceFits,rem.trans (by omega),pow.trans (by omega),amount.trans (by omega)⟩
  · rw [ite_eq_right selected]
    exact unchanged

/-- A stored table update increases each remainder and power width by at most one. -/
theorem steinerChargeWeightedStateRows_widths {n key cost remainder power amount : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) (widths : ∀ row ∈ rows, row.StoredWidths key cost remainder power amount) :
    ∀ row ∈ steinerChargeWeightedStateRows cut rows, row.StoredWidths key cost (remainder+1) (power+1) (amount+power+1) := by
  intro row member
  obtain ⟨old,present,rfl⟩ := List.mem_map.mp member
  exact steinerChargeWeightedStateRow_widths cut old (widths old present)

private theorem storedWeightedRowKeyLength {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryArcRows [steinerUnaryArcValues row.arc]).length = row.arc.1.val+row.arc.2.val+2 := by
  rw [steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,encodeSteinerUnaryEndpointValues,List.length_append,List.length_cons,
    List.length_replicate,List.length_nil]
  omega

private theorem storedWeightedRowLength {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryWeightedStateRow row).length = row.arc.1.val+row.arc.2.val+2+
      match row.paid with
      | none => 1
      | some (price,state) => price.length+state.remainder.length+state.power.length+state.amount.length+5 := by
  let K : List SteinerAlignmentSymbol := (encodeSteinerUnaryArcRows [steinerUnaryArcValues row.arc]).map Sum.inl
  have key : K.length = row.arc.1.val+row.arc.2.val+2 := by simpa only [K,List.length_map] using storedWeightedRowKeyLength row
  cases paid : row.paid with
  | none =>
    have shape : encodeSteinerUnaryWeightedStateRow row = K++[Sum.inr (false,true)] := by
      simp only [encodeSteinerUnaryWeightedStateRow,paid]
      rfl
    rw [shape,List.length_append,key]
    rfl
  | some entry =>
    obtain ⟨price,state⟩ := entry
    have shape : encodeSteinerUnaryWeightedStateRow row = K++Sum.inr (true,false)::encodeSteinerBinaryWeightedCharge price state := by
      simp only [encodeSteinerUnaryWeightedStateRow,paid]
      rfl
    rw [shape,List.length_append,key]
    simp only [encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord,List.length_append,List.length_cons,List.length_map,List.length_nil]
    omega

private theorem storedWeightedRowWidthsCovered {n bound : ℕ} (row : BinaryWeightedPairRow (Fin n))
    (fits : (encodeSteinerUnaryWeightedStateRow row).length ≤ bound) : row.StoredWidths bound bound bound bound bound := by
  rw [storedWeightedRowLength] at fits
  cases paid : row.paid with
  | none =>
    simp only [paid] at fits
    refine ⟨by omega,?_⟩
    intro price state actual
    rw [paid] at actual
    contradiction
  | some entry =>
    obtain ⟨price,state⟩ := entry
    simp only [paid] at fits
    refine ⟨by omega,?_⟩
    intro other otherState actual
    have same := Option.some.inj (paid.symm.trans actual)
    cases same
    exact ⟨by omega,by omega,by omega,by omega⟩

private theorem storedWeightedRowFitsOfMember {n : ℕ} {rows : List (BinaryWeightedPairRow (Fin n))}
    {row : BinaryWeightedPairRow (Fin n)} (member : row ∈ rows) :
    (encodeSteinerUnaryWeightedStateRow row).length ≤ (encodeSteinerUnaryWeightedStateTable rows).length := by
  induction rows with
  | nil => cases member
  | cons other rows ih =>
    simp only [encodeSteinerUnaryWeightedStateTable,List.flatMap_cons,List.length_append,List.length_singleton]
    rcases List.mem_cons.mp member with same | tail
    · subst other
      omega
    · have fits := ih tail
      change (encodeSteinerUnaryWeightedStateRow row).length ≤ (encodeSteinerUnaryWeightedStateTable rows).length at fits
      unfold encodeSteinerUnaryWeightedStateTable at fits
      omega

private theorem storedWeightedTableCount {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) :
    rows.length ≤ (encodeSteinerUnaryWeightedStateTable rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    simp only [encodeSteinerUnaryWeightedStateTable,List.flatMap_cons,List.length_cons,List.length_append]
    unfold encodeSteinerUnaryWeightedStateTable at ih
    omega

private theorem storedWeightedRowLengthBound {n key cost remainder power amount : ℕ} (row : BinaryWeightedPairRow (Fin n))
    (widths : row.StoredWidths key cost remainder power amount) :
    (encodeSteinerUnaryWeightedStateRow row).length ≤ key+cost+remainder+power+amount+5 := by
  rw [storedWeightedRowLength]
  have k := widths.1
  cases paid : row.paid with
  | none => dsimp only; omega
  | some entry =>
    obtain ⟨price,state⟩ := entry
    obtain ⟨cost,rem,pow,amt⟩ := widths.2 price state paid
    dsimp only
    omega

/-- Uniform word widths give an explicit length budget for the compact stored table. -/
theorem encodeSteinerUnaryWeightedStateTable_length_le_of_widths {n key cost remainder power amount : ℕ}
    (rows : List (BinaryWeightedPairRow (Fin n))) (widths : ∀ row ∈ rows, row.StoredWidths key cost remainder power amount) :
    (encodeSteinerUnaryWeightedStateTable rows).length ≤ rows.length*(key+cost+remainder+power+amount+6) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    let size := key+cost+remainder+power+amount+6
    have head := storedWeightedRowLengthBound row (widths row List.mem_cons_self)
    have tail := ih (fun row member => widths row (List.mem_cons_of_mem _ member))
    change (encodeSteinerUnaryWeightedStateTable rows).length ≤ rows.length*size at tail
    have shape : (encodeSteinerUnaryWeightedStateTable (row::rows)).length =
        (encodeSteinerUnaryWeightedStateRow row).length+1+(encodeSteinerUnaryWeightedStateTable rows).length := by
      simp only [encodeSteinerUnaryWeightedStateTable,List.flatMap_cons,List.length_append,List.length_singleton]
    rw [shape]
    change _ ≤ (rows.length+1)*size
    rw [Nat.succ_mul]
    omega

/-- The chronological fold of cut charges keeps the row count exactly. -/
theorem steinerChargeWeightedStateRows_fold_count {n : ℕ} (cuts : List (List (Fin n × Fin n)))
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    (cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows).length = rows.length := by
  induction cuts generalizing rows with
  | nil => rfl
  | cons cut cuts ih =>
    rw [List.foldl_cons,ih]
    exact List.length_map _

/-- A bounded number of cut charges gives linear remainder and power growth and quadratic numerator growth. -/
theorem steinerChargeWeightedStateRows_fold_widths {n : ℕ} (cuts : List (List (Fin n × Fin n)))
    (rows : List (BinaryWeightedPairRow (Fin n))) (key cost remainder power amount : ℕ)
    (widths : ∀ row ∈ rows, row.StoredWidths key cost remainder power amount) :
    ∀ row ∈ cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows,
      row.StoredWidths key cost (remainder+cuts.length) (power+cuts.length) (amount+cuts.length*(power+cuts.length+1)) := by
  induction cuts generalizing rows remainder power amount with
  | nil => simpa only [List.foldl_nil,List.length_nil,Nat.add_zero,Nat.zero_mul] using widths
  | cons cut cuts ih =>
    have advanced := steinerChargeWeightedStateRows_widths cut rows widths
    intro row member
    have next := ih (steinerChargeWeightedStateRows cut rows) (remainder+1) (power+1) (amount+power+1) advanced row member
    have rem : remainder+1+cuts.length ≤ remainder+(cut::cuts).length := by simp only [List.length_cons]; omega
    have pow : power+1+cuts.length ≤ power+(cut::cuts).length := by simp only [List.length_cons]; omega
    have amt : amount+power+1+cuts.length*(power+1+cuts.length+1) ≤
        amount+(cut::cuts).length*(power+(cut::cuts).length+1) := by
      simp only [List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      rw [show power+1+cuts.length+1 = power+(cuts.length+1)+1 by omega]
      omega
    exact next.relax rem pow amt

/-- The stored table stays within this cubic length bound when both the initial table and the number of charges fit. -/
def steinerUnaryWeightedStoredTableGrowth (size : ℕ) : ℕ := size*(size*(2*size+1)+7*size+6)

/-- Starting from a compact table of length at most `size`, any list of at most `size` cuts preserves a polynomial frame size. -/
theorem steinerUnaryWeightedStateTable_fold_length_le {n : ℕ} (cuts : List (List (Fin n × Fin n)))
    (rows : List (BinaryWeightedPairRow (Fin n))) (size : ℕ) (input : (encodeSteinerUnaryWeightedStateTable rows).length ≤ size)
    (fuel : cuts.length ≤ size) :
    (encodeSteinerUnaryWeightedStateTable (cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows)).length ≤
      steinerUnaryWeightedStoredTableGrowth size := by
  let result := cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows
  have initial (row : BinaryWeightedPairRow (Fin n)) (member : row ∈ rows) : row.StoredWidths size size size size size :=
    storedWeightedRowWidthsCovered row ((storedWeightedRowFitsOfMember member).trans input)
  have widths := steinerChargeWeightedStateRows_fold_widths cuts rows size size size size size initial
  have length := encodeSteinerUnaryWeightedStateTable_length_le_of_widths result widths
  have count : result.length ≤ size := by
    change (cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows).length ≤ size
    rw [steinerChargeWeightedStateRows_fold_count]
    exact (storedWeightedTableCount rows).trans input
  have amount : cuts.length*(size+cuts.length+1) ≤ size*(2*size+1) :=
    Nat.mul_le_mul fuel (by omega)
  exact length.trans (Nat.mul_le_mul count (by omega))

end OnlineReachabilityPreservers
