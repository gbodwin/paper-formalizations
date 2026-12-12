import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.MachineRowMajorMaskRead

/-! Pack one decoded cut mask as one-bit words in the addressed trie. -/
namespace DirectedFlowCutGap.PhysicalCertificateMaskReads

open BinaryArithmetic (Bits)
open StoredCorridorCutMask (Mask)
open RationalExactEdgeOracle (Edge)
open AddressedVectorRead (Gathered)
open EncodedRoundingInput (tabulate tabulate_bound tabulate_get arrayBound)
open MachineRowMajorMaskRead (locate)

private def wordCell {n : Nat} (mask : Mask n) (i : Fin (n*n)) : Bits × Nat :=
  let cell := EncodedArrayStorage.readCallback mask i
  ([cell.1],cell.2+3)

private def words {n : Nat} (mask : Mask n) : Vector Bits (n*n) × Nat :=
  tabulate (wordCell mask)

private theorem words_get {n : Nat} (mask : Mask n) (i : Fin (n*n)) :
    (words mask).1[i.val] = [mask[i.val]] := by
  rw [words,tabulate_get _ i]
  rfl

private theorem words_paid {n : Nat} (mask : Mask n) :
    (words mask).2 ≤ n*n*10+arrayBound (n*n) :=
  tabulate_bound _ 10 (fun _ => le_rfl)

private def positions {n : Nat} (edges : List (Edge n)) : List (Fin (n*n)) × Nat :=
  let checked := edges.map locate
  (checked.map Prod.fst,(checked.map Prod.snd).sum+3*edges.length+2)

private theorem positions_value {n : Nat} (edges : List (Edge n)) :
    (positions edges).1 = edges.map (fun e => finProdFinEquiv e) := by
  simp [positions,List.map_map,Function.comp_def,MachineRowMajorMaskRead.locate_value]

private theorem positions_paid {n : Nat} (edges : List (Edge n)) :
    (positions edges).2 ≤ edges.length*(MachineRowMajorMaskRead.budget n+3)+2 := by
  let checked := edges.map locate
  have paid : ∀ fee ∈ checked.map Prod.snd, fee ≤ MachineRowMajorMaskRead.budget n := by
    intro fee h
    obtain ⟨⟨i,c⟩,member,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,_,eq⟩ := List.mem_map.mp member
    rw [← show (locate e).2 = c from congrArg Prod.snd eq]
    exact MachineRowMajorMaskRead.locate_paid e (Nat.size_le.mpr Nat.lt_two_pow_self)
  have total := List.sum_le_length_nsmul (checked.map Prod.snd) _ paid
  simp only [checked,List.length_map,nsmul_eq_mul] at total
  unfold positions
  rw [Nat.mul_add, Nat.mul_comm edges.length 3]
  exact Nat.add_le_add_right (Nat.add_le_add_right total _) _

def gather {n : Nat} (mask : Mask n) (edges : List (Edge n)) (source : Bits) : Option (Gathered 1) :=
  let setup := words mask
  let addresses := positions edges
  (AddressedVectorSetup.gather [] setup.1 addresses.1 source).map fun result =>
    {result with operations := setup.2+addresses.2+result.operations+4}

def budget (n count : Nat) : Nat :=
  n*n*10+arrayBound (n*n)+(count*(MachineRowMajorMaskRead.budget n+3)+2) +
    AddressedVectorSetup.gatherBudget (n*n) count (n*n+1) 1 + 4

theorem gather_spec {n : Nat} (mask : Mask n) (edges : List (Edge n)) (source : Bits) :
    ∃ out, gather mask edges source = some out ∧
      out.words = edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]) ∧
      out.state.source = source ∧ out.operations ≤ budget n edges.length := by
  have width : (n*n+1).size ≤ n*n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cells : ∀ i : Fin (n*n), ((words mask).1[i.val]).length ≤ 1 := by
    intro i
    rw [words_get]
    rfl
  obtain ⟨out,ran,seen,tape,paid⟩ := AddressedVectorSetup.gather_spec [] (words mask).1
    (positions edges).1 source (B := n*n+1) (by simp) width cells
  rw [positions_value] at seen paid
  rw [List.length_map] at paid
  have equal : ((edges.map fun e => finProdFinEquiv e).map fun i => (words mask).1[i.val]) =
      edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]) := by
    simp only [List.map_map,Function.comp_def,words_get,StoredCorridorCutMask.read,
      EncodedArrayStorage.readCallback]
  refine ⟨{out with operations := (words mask).2+(positions edges).2+out.operations+4},
    ?_,seen.trans equal,tape,?_⟩
  · simp only [gather,ran,Option.map_some]
  · unfold budget
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (words_paid mask) (positions_paid edges)) paid) 4


private def trimming {R : Type*} [Semiring R] (width : R) : R :=
  AddressedWordOutput.budget 28 (18*width+12) (2*width+1) width + 8*(2*width+2)

private def rowAddress {R : Type*} [Semiring R] (width : R) : R :=
  let p := 2*width
  let s := 3*width
  let product := MachineNaturalProduct.budget p+8*(2*p+3)+trimming (2*p+1)+4
  let addition := MachineNaturalSum.budget s+8*(2*s+3)+trimming (s+1)+4
  48*(width+1)^2+product+addition+128*(2*width+2)^2+6

private def envelope {R : Type*} [Semiring R] (n count : R) : R :=
  n*n*10+((n*n)^2+15*(n*n)+2)+(count*(rowAddress n+3)+2) +
    AddressedVectorSetup.gatherBudget (n*n) count (n*n+1) 1 + 4

private theorem envelope_eq (n count : Nat) : envelope n count = budget n count := rfl

noncomputable def budgetPolynomial : Polynomial Nat := envelope Polynomial.X Polynomial.X

private theorem budgetPolynomial_eval (span : Nat) :
    budgetPolynomial.eval span = envelope span span := by
  simp [budgetPolynomial,envelope,rowAddress,trimming,MachineNaturalProduct.budget_eval,
    MachineNaturalSum.budget_eval,AddressedWordOutput.budget_eval,AddressedVectorSetup.gatherBudget_eval]

private theorem envelope_mono {n count cap : Nat} (nFits : n ≤ cap) (countFits : count ≤ cap) :
    envelope n count ≤ envelope cap cap := by
  unfold envelope rowAddress trimming MachineNaturalProduct.budget MachineNaturalProduct.fuel
    MachineNaturalSum.budget MachineNaturalSum.fuel AddressedWordOutput.budget
    AddressedVectorSetup.gatherBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem gather_polynomial {n : Nat} (mask : Mask n) (edges : List (Edge n)) (source : Bits) :
    ∃ out, gather mask edges source = some out ∧
      out.words = edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]) ∧
      out.state.source = source ∧ out.operations ≤ budgetPolynomial.eval (n+edges.length+1) := by
  obtain ⟨out,ran,words,tape,paid⟩ := gather_spec mask edges source
  rw [budgetPolynomial_eval]
  rw [← envelope_eq] at paid
  exact ⟨out,ran,words,tape,paid.trans (envelope_mono (by omega) (by omega))⟩


open ImmutableReferenceSimulation (BitState eraseState)

structure Prepared where
  state : BitState 1
  operations : Nat

/-- Install the supplied mask once for any collection of read-only requests. -/
def prepare {n : Nat} (mask : Mask n) (source : Bits) : Prepared :=
  let payload := words mask
  let stored := AddressedVectorSetup.pack (0 : Fin 1) [] payload.1 source
  ⟨stored.1,payload.2+stored.2+4⟩

def prepareBudget (n : Nat) : Nat :=
  n*n*10+arrayBound (n*n)+AddressedVectorSetup.packBudget (n*n) (n*n+1) 1+4

theorem prepare_paid {n : Nat} (mask : Mask n) (source : Bits) :
    (prepare mask source).operations ≤ prepareBudget n := by
  have width : (n*n+1).size ≤ n*n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cells (i : Fin (n*n)) : ((words mask).1[i.val]).length ≤ 1 := by
    rw [words_get]
    rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,paid⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] (words mask).1 source (B := n*n+1) (by simp) width cells
  exact Nat.add_le_add_right (Nat.add_le_add (words_paid mask) paid) _

def lookup {n : Nat} (ready : Prepared) (edges : List (Edge n)) : Option (List Bits × Bits × Nat) :=
  let addresses := positions edges
  (AddressedVectorRead.readMany ready.state .r1 [] addresses.1).map fun result =>
    (result.1,ready.state.source,addresses.2+result.2+4)

def lookupBudget (n count : Nat) : Nat :=
  (count*(MachineRowMajorMaskRead.budget n+3)+2) +
    count*(AddressedVectorRead.budget (AddressedVectorSetup.heapBudget (n*n) (n*n+1) 1) (n*n+1)+8)+8

theorem lookup_prepared_spec {n : Nat} (mask : Mask n) (source : Bits) (edges : List (Edge n)) :
    ∃ fee ≤ lookupBudget n edges.length,
      lookup (prepare mask source) edges =
        some (edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]),source,fee) := by
  let payload := (words mask).1
  let initial := AddressedVectorSetup.pack (0 : Fin 1) [] payload source
  have width : (n*n+1).size ≤ n*n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cells (i : Fin (n*n)) : payload[i.val].length ≤ 1 := by
    change ((words mask).1[i.val]).length ≤ 1
    rw [words_get]
    rfl
  obtain ⟨stored,reference,related,layout,_,fits,trie,tape,space,_⟩ :=
    AddressedVectorSetup.pack_spec (0 : Fin 1) [] payload source (B := n*n+1) (by simp) width cells
  have held : PayloadTrieReadProgram.Trie (eraseState initial.1).heap
      ((eraseState initial.1).registers.get .r1) stored.tree := trie
  have dim : (n*n).size ≤ n*n+1 := (Nat.size_le_size (Nat.le_succ _)).trans width
  obtain ⟨reads,readFee,ran⟩ := AddressedVectorRead.readMany_spec initial.1 .r1 [] payload
    (positions edges).1 stored reference fits held related layout (by simp) dim space
  have congruent : ((positions edges).1.map fun i => payload[i.val]) =
      edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]) := by
    simp only [positions_value,List.map_map,Function.comp_def,payload,words_get,
      StoredCorridorCutMask.read,EncodedArrayStorage.readCallback]
  have length : (positions edges).1.length = edges.length := by rw [positions_value,List.length_map]
  refine ⟨(positions edges).2+reads+4,?_,?_⟩
  · rw [length] at readFee
    unfold lookupBudget
    have paid := Nat.add_le_add (positions_paid edges) readFee
    exact (Nat.add_le_add_right paid 4).trans_eq (by omega)
  · change (AddressedVectorRead.readMany initial.1 .r1 [] (positions edges).1).map _ = _
    rw [ran]
    simp only [Option.map_some, congruent]
    exact congrArg (fun tape => some (edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]),tape,
      (positions edges).2+reads+4)) tape

end DirectedFlowCutGap.PhysicalCertificateMaskReads
