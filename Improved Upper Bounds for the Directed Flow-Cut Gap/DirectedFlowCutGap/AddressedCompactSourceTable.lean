import DirectedFlowCutGap.AddressedCompactTerminalAccess
import DirectedFlowCutGap.BinaryCoverReadback
import DirectedFlowCutGap.WordPairTableRead
import DirectedFlowCutGap.AddressedCachedTableRead

/-! Read a literal table of word pairs from a stable reached compact root. -/
namespace DirectedFlowCutGap.AddressedCompactSourceTable

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open AddressedCompactTerminalAccess (cell cell_value cell_metered)
open AddressedCompactResourcePolynomial (lookupWork)
open PhysicalCoverAccess (Read readListWith readWordWith)
open WordPairTableRead (Table)
open BooleanTableRead (BoolList)

private def row (get : Bits → Read (Cell Bits)) (words : ℕ) (index : Bits) : Read (Bits × Bits) := do
  let .pair first second ← get index | Read.failure
  let left ← readWordWith get words first
  let right ← readWordWith get words second
  pure (left,right)

def read {C : ℕ} (frame : Machine C) (size : ℕ) (root : Bits) : Read (List (Bits × Bits)) :=
  readListWith (cell frame) (row (cell frame) size) size root

private theorem observe {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (index : Bits) {c : Cell ℕ}
    (stored : (eraseHeap logical.heap)[value index]?=some c) :
    ∃ found, (cell frame index).1=some found ∧ eraseCell found=c := by
  have logicalRead := lookup_refines index logical.heap
  change Option.map eraseCell (PhysicalCoverAccess.access logical.heap index).1=_ at logicalRead
  rw [← cell_value related index,stored] at logicalRead
  cases seen : (cell frame index).1 with
  | none => simp only [seen,Option.map_none,reduceCtorEq] at logicalRead
  | some found =>
    simp only [seen,Option.map_some,Option.some.injEq] at logicalRead
    exact ⟨found,rfl,logicalRead⟩

private theorem observedNil {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (index : Bits)
    (stored : (eraseHeap logical.heap)[value index]?=some .nil) : (cell frame index).1=some .nil := by
  obtain ⟨found,read,shape⟩ := observe related index stored
  cases found <;> simp_all only [eraseCell,Cell.map,reduceCtorEq]

private theorem observedPair {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (index : Bits) {left right : ℕ}
    (stored : (eraseHeap logical.heap)[value index]?=some (.pair left right)) :
    ∃ a b, (cell frame index).1=some (.pair a b) ∧ value a=left ∧ value b=right := by
  obtain ⟨found,read,shape⟩ := observe related index stored
  cases found with
  | nil => simp only [eraseCell,Cell.map,reduceCtorEq] at shape
  | flag _ => simp only [eraseCell,Cell.map,reduceCtorEq] at shape
  | pair a b => exact ⟨a,b,read,Cell.pair.inj shape⟩

private theorem word_value {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (index : Bits) {bits : Bits}
    (stored : BoolList (eraseHeap logical.heap) (value index) bits) :
    (readWordWith (cell frame) logical.heap.length index).1=some bits :=
  (BinaryCoverReadback.readWordWithLookup_value _ _ _ (cell_value related)).trans
    ((PhysicalCoverAccess.readWord_value _ _).trans (PhysicalCoverReader.readWord_eq stored))

private theorem row_value {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (index : Bits) {left right : ℕ} {a b : Bits}
    (stored : (eraseHeap logical.heap)[value index]?=some (.pair left right))
    (first : BoolList (eraseHeap logical.heap) left a) (second : BoolList (eraseHeap logical.heap) right b) :
    (row (cell frame) logical.heap.length index).1=some (a,b) := by
  obtain ⟨p,q,read,leftWord,rightWord⟩ := observedPair related index stored
  have x := word_value related p (leftWord.symm ▸ first)
  have y := word_value related q (rightWord.symm ▸ second)
  simp only [row,Read.bind_value,read,Option.bind_some,x,y,Read.pure_value]

private theorem read_value_at {C root : ℕ} {frame : Machine C} {logical : BitState C} {rows : List (Bits × Bits)}
    (related : Represents frame logical) (stored : Table (eraseHeap logical.heap) root rows) :
    ∀ (fuel : ℕ) (index : Bits), value index=root → rows.length<fuel →
      (readListWith (cell frame) (row (cell frame) logical.heap.length) fuel index).1=some rows := by
  induction stored with
  | nil present =>
    intro fuel index address fits
    cases fuel with
    | zero => omega
    | succ n =>
      have hit := observedNil related index (address.symm ▸ present)
      simp only [readListWith,Read.bind_value,hit,Option.bind_some,Read.pure_value]
  | cons present entry left right tail ih =>
    intro fuel index address fits
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨p,q,hit,rowAddress,tailAddress⟩ := observedPair related index (address.symm ▸ present)
      have item := row_value related p (rowAddress.symm ▸ entry) left right
      have rest := ih n q tailAddress (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using fits)
      simp only [readListWith,Read.bind_value,hit,Option.bind_some,item,rest,Read.pure_value]

private structure LookupBound (get : Bits → Read (Cell Bits)) (width fee : ℕ) : Prop where
  charge : ∀ {index}, index.length ≤ width → (get index).2 ≤ fee
  fields : ∀ {index a b}, (get index).1=some (.pair a b) → a.length ≤ width ∧ b.length ≤ width

private theorem row_paid {get : Bits → Read (Cell Bits)} {width fee words : ℕ}
    (meter : LookupBound get width fee) {index : Bits} (fits : index.length ≤ width) :
    (row get words index).2 ≤ fee+2*(words*(fee+fee)) := by
  unfold row
  apply Read.bind_bound (meter.charge fits)
  intro c seen
  cases c with
  | nil => exact Nat.zero_le _
  | flag bit => exact Nat.zero_le _
  | pair a b =>
    have bounds := meter.fields seen
    let perWord := words*(fee+fee)
    have left : (readWordWith get words a).2 ≤ perWord :=
      BinaryCoverReadback.readWordWithLookup_paid bounds.1 meter.charge meter.fields
    have right : (readWordWith get words b).2 ≤ perWord :=
      BinaryCoverReadback.readWordWithLookup_paid bounds.2 meter.charge meter.fields
    rw [two_mul]
    apply Read.bind_bound left
    intro _ _
    apply (Read.bind_bound right (later:=0) ?_).trans_eq (Nat.add_zero _)
    intro _ _
    exact Nat.le_refl _

private theorem read_paid_at {get : Bits → Read (Cell Bits)} {width fee words : ℕ}
    (meter : LookupBound get width fee) (fuel : ℕ) {index : Bits} (fits : index.length ≤ width) :
    (readListWith get (row get words) fuel index).2 ≤ fuel*(fee+(fee+2*(words*(fee+fee)))) := by
  induction fuel generalizing index with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    unfold readListWith
    rw [Nat.succ_mul]
    let rowFee := fee+2*(words*(fee+fee))
    refine (Read.bind_bound (meter.charge fits) (later:=rowFee+n*(fee+rowFee)) ?_).trans ?_
    · intro c seen
      cases c with
      | nil => exact Nat.zero_le _
      | flag _ => exact Nat.zero_le _
      | pair a b =>
        have bounds := meter.fields seen
        apply Read.bind_bound (row_paid meter bounds.1)
        intro _ _
        apply (Read.bind_bound (ih bounds.2) (later:=0) ?_).trans_eq (Nat.add_zero _)
        intro _ _
        exact Nat.le_refl _
    · dsimp only [rowFee]
      omega

def budget {R : Type*} [Semiring R] (size fee : R) : R := size*(fee+(fee+2*(size*(fee+fee))))

theorem read_spec {C H B P A : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (bounded : logical.Bounded H B) (physical : frame.physical.records ≤ P)
    (base : frame.base.length ≤ A) (root : Bits) (rootFits : root.length ≤ B) {rows : List (Bits × Bits)}
    (stored : Table (eraseHeap logical.heap) (value root) rows) :
    (read frame logical.heap.length root).1=some rows ∧
      (read frame logical.heap.length root).2 ≤ budget H (lookupWork P A B+4) := by
  have size : logical.heap.length ≤ H := by
    have records := bounded.1
    unfold State.records at records
    omega
  have width : frame.next.length ≤ B := by rw [related.next]; exact bounded.2.1
  let fee := lookupWork P A B+4
  have meter : LookupBound (cell frame) B fee :=
    ⟨fun fits => cell_metered related physical base width fits,
      fun {index _ _} seen => lookup_bounded bounded.2.2.1 ((cell_value related index).symm.trans seen)⟩
  have charge := read_paid_at (words:=logical.heap.length) meter logical.heap.length rootFits
  refine ⟨read_value_at related stored _ _ rfl (AddressedCachedTableRead.row_count stored), charge.trans ?_⟩
  unfold budget
  gcongr

open Polynomial in
theorem budget_eval (size fee : Polynomial ℕ) (x : ℕ) :
    (budget size fee).eval x=budget (size.eval x) (fee.eval x) := by
  simp only [budget,eval_mul,eval_add,eval_ofNat]

end DirectedFlowCutGap.AddressedCompactSourceTable
