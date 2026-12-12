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


open CachedReferenceExecution (FastState)

private def readManyFromCache {C n : Nat} (prior : FastState C)
    (root : ImmutableReferenceSimulation.Reg) (base : Bits) : List (Fin n) → Option (List Bits × Nat)
  | [] => some ([],4)
  | i::rest => do
    let item ← AddressedVectorRead.readObservationRetained prior root base i
    let word ← item.1
    let tail ← readManyFromCache prior root base rest
    return (word::tail.1,item.2+tail.2+8)

private theorem readManyFromCache_eq {C n : Nat} (prior : FastState C)
    (root : ImmutableReferenceSimulation.Reg) (base : Bits) (indices : List (Fin n)) :
    readManyFromCache prior root base indices = AddressedVectorRead.readMany prior.freeze root base indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [readManyFromCache,AddressedVectorRead.readMany,AddressedVectorRead.readObservationRetained_eq,ih]
    cases AddressedVectorRead.read prior.freeze root base i <;> rfl

structure CachedMask where
  cache : FastState 1
  operations : Nat

/-- Build one native lookup cache from the prepared addressed state. -/
def prepareCached {n : Nat} (mask : Mask n) (source : Bits) : CachedMask :=
  let ready := prepare mask source
  ⟨FastState.ofReference ready.state,ready.operations⟩

def lookupCached {n : Nat} (ready : CachedMask) (edges : List (Edge n)) : Option (List Bits × Bits × Nat) :=
  let addresses := positions edges
  (readManyFromCache ready.cache .r1 [] addresses.1).map fun result =>
    (result.1,ready.cache.source,addresses.2+result.2+4)

theorem lookupCached_eq {n : Nat} (mask : Mask n) (source : Bits) (edges : List (Edge n)) :
    lookupCached (prepareCached mask source) edges = lookup (prepare mask source) edges := by
  simp only [lookupCached,lookup,prepareCached,readManyFromCache_eq,
    CachedReferenceExecution.freeze_ofReference]
  rfl

theorem prepareCached_paid {n : Nat} (mask : Mask n) (source : Bits) :
    (prepareCached mask source).operations ≤ prepareBudget n := prepare_paid mask source

theorem lookupCached_spec {n : Nat} (mask : Mask n) (source : Bits) (edges : List (Edge n)) :
    ∃ fee ≤ lookupBudget n edges.length,
      lookupCached (prepareCached mask source) edges =
        some (edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]),source,fee) := by
  rw [lookupCached_eq]
  exact lookup_prepared_spec mask source edges


open ImmutableReferenceSimulation (Heap appendCell appendCell_bound)

private def installCache (saved : CachedReferenceHeap.Store) : Heap → CachedReferenceHeap.Store × Nat
  | [] => (saved,0)
  | cell::rest =>
    let appended := CachedReferenceHeap.append saved cell
    let later := installCache appended.1 rest
    (later.1,appended.2+later.2)

private theorem installCache_value (saved : CachedReferenceHeap.Store) (heap : Heap) :
    (installCache saved heap).1 = heap.foldl CachedReferenceHeap.push saved := by
  induction heap generalizing saved with
  | nil => rfl
  | cons cell rest ih => simp [installCache,CachedReferenceHeap.append,ih]

private theorem installCache_paid (saved : CachedReferenceHeap.Store) (heap : Heap) {cap width : Nat}
    (savedFits : Heap.Bounded width saved.cells.toList) (heapFits : Heap.Bounded width heap)
    (fits : saved.cells.size+heap.length ≤ cap) :
    (installCache saved heap).2 ≤ heap.length*(10*cap*(width+1)) := by
  induction heap generalizing saved with
  | nil => simp [installCache]
  | cons cell rest ih =>
    let appended := CachedReferenceHeap.append saved cell
    have cellFits := heapFits cell List.mem_cons_self
    have restFits : Heap.Bounded width rest := fun item present => heapFits item (List.mem_cons_of_mem _ present)
    have stored : appended.1.cells.toList = saved.cells.toList++[cell] :=
      CachedReferenceHeap.push_value _ _
    have grown : appended.1.cells.size = saved.cells.size+1 := by
      simpa only [Array.length_toList,List.length_append,List.length_singleton] using congrArg List.length stored
    have nextFits : Heap.Bounded width appended.1.cells.toList := by
      rw [stored]
      intro item member
      cases List.mem_append.mp member with
      | inl old => exact savedFits item old
      | inr newest =>
        rw [List.mem_singleton.mp newest]
        exact cellFits
    have future := ih appended.1 nextFits restFits (by rw [grown]; simp only [List.length_cons] at fits; omega)
    have feeSame : appended.2 = (appendCell saved.cells.toList cell).2 :=
      congrArg Prod.snd (CachedReferenceHeap.append_eq saved cell)
    have thisFee := appendCell_bound savedFits cellFits
    rw [Array.length_toList,← feeSame] at thisFee
    have first : appended.2 ≤ 10*cap*(width+1) :=
      thisFee.trans (by gcongr; simp only [List.length_cons] at fits; omega)
    change appended.2+(installCache appended.1 rest).2 ≤ (cell::rest).length*(10*cap*(width+1))
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add first future).trans_eq (Nat.add_comm _ _)

def cacheCost {R : Type*} [Semiring R] (heap : R) : R := heap*(10*heap*(heap+1))

/-- Charge one construction of the native cache by the reference append ledger. -/
def prepareMeteredCache {n : Nat} (mask : Mask n) (source : Bits) : CachedMask :=
  let ready := prepare mask source
  let cache := installCache CachedReferenceHeap.empty ready.state.heap
  let before := ready.state
  ⟨⟨cache.1,before.next,before.registers,before.stack,before.pc,before.source⟩,
    ready.operations+cache.2+4⟩

theorem prepareMeteredCache_value {n : Nat} (mask : Mask n) (source : Bits) :
    (prepareMeteredCache mask source).cache = (prepareCached mask source).cache := by
  simp only [prepareMeteredCache,prepareCached,installCache_value]
  rfl

theorem prepareMeteredCache_paid {n : Nat} (mask : Mask n) (source : Bits) :
    (prepareMeteredCache mask source).operations ≤
      prepareBudget n+cacheCost (AddressedVectorSetup.heapBudget (n*n) (n*n+1) 1)+4 := by
  let ready := prepare mask source
  let h := ready.state.heap.length
  let H := AddressedVectorSetup.heapBudget (n*n) (n*n+1) 1
  have width : (n*n+1).size ≤ n*n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cells (i : Fin (n*n)) : ((words mask).1[i.val]).length ≤ 1 := by rw [words_get]; rfl
  obtain ⟨_,_,_,_,_,fits,_,_,heapCap,_⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] (words mask).1 source (B := n*n+1) (by simp) width cells
  have bounds : Heap.Bounded h ready.state.heap := fits.2.2.2.1
  have fitsLength : CachedReferenceHeap.empty.cells.size+ready.state.heap.length ≤ h := by
    simp [h,CachedReferenceHeap.empty]
  have increment := installCache_paid CachedReferenceHeap.empty ready.state.heap
    (cap := h) (width := h) (by simp [Heap.Bounded,CachedReferenceHeap.empty]) bounds fitsLength
  have hBound : h ≤ H := heapCap
  have total : (installCache CachedReferenceHeap.empty ready.state.heap).2 ≤ cacheCost H := by
    apply increment.trans
    change cacheCost h ≤ cacheCost H
    unfold cacheCost
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_paid mask source) total) 4

theorem lookupMeteredCache_spec {n : Nat} (mask : Mask n) (source : Bits) (edges : List (Edge n)) :
    ∃ fee ≤ lookupBudget n edges.length,
      lookupCached (prepareMeteredCache mask source) edges =
        some (edges.map (fun e => [(StoredCorridorCutMask.read mask e).1]),source,fee) := by
  simpa only [lookupCached,prepareMeteredCache_value] using lookupCached_spec mask source edges


/-- Prepare all support masks once and retain their addressed lookup caches. -/
def prepareSupports {n s : Nat} (masks : Fin s → Mask n) (source : Bits) : Vector CachedMask s × Nat :=
  tabulate fun i =>
    let ready := prepareMeteredCache (masks i) source
    (ready,ready.operations)

def supportPrepareBudget (n s : Nat) : Nat :=
  s*(prepareBudget n+cacheCost (AddressedVectorSetup.heapBudget (n*n) (n*n+1) 1)+4)+arrayBound s

theorem prepareSupports_paid {n s : Nat} (masks : Fin s → Mask n) (source : Bits) :
    (prepareSupports masks source).2 ≤ supportPrepareBudget n s :=
  tabulate_bound _ _ (fun i => prepareMeteredCache_paid (masks i) source)

def readSupport {n s : Nat} (prepared : Vector CachedMask s) (i : Fin s) (e : Edge n) : Bool × Nat :=
  match lookupCached prepared[i.val] [e] with
  | some ([[flag]],_,fee) => (flag,fee+4)
  | _ => (false,4)

theorem readSupport_spec {n s : Nat} (masks : Fin s → Mask n) (source : Bits)
    (i : Fin s) (e : Edge n) :
    (readSupport (prepareSupports masks source).1 i e).1 =
      (StoredCorridorCutMask.read (masks i) e).1 ∧
    (readSupport (prepareSupports masks source).1 i e).2 ≤ lookupBudget n 1+4 := by
  have prepared : (prepareSupports masks source).1[i.val] = prepareMeteredCache (masks i) source := by
    unfold prepareSupports
    rw [tabulate_get _ i]
  obtain ⟨fee,paid,answer⟩ := lookupMeteredCache_spec (masks i) source [e]
  unfold readSupport
  rw [prepared,answer]
  change (StoredCorridorCutMask.read (masks i) e).1 = (StoredCorridorCutMask.read (masks i) e).1 ∧
    fee+4 ≤ lookupBudget n 1+4
  exact ⟨rfl,Nat.add_le_add_right paid 4⟩


/-- Form the incidence views using the flags actually read from the prepared heap. -/
def reshapeSupport {n s : Nat} (prepared : Vector CachedMask s) (i : Fin s) :
    BinaryFractionalWalkOracle.Adjacency n × Nat :=
  MeasuredDirectDemandMask.table (fun u v => readSupport prepared i (u,v))

theorem reshapeSupport_spec {n s : Nat} (masks : Fin s → Mask n) (source : Bits) (i : Fin s) :
    (reshapeSupport (n := n) (prepareSupports masks source).1 i).1 =
      DirectDemandWire.mask (StoredCorridorCutMask.toCut (masks i)) ∧
    (reshapeSupport (n := n) (prepareSupports masks source).1 i).2 ≤
      MeasuredDirectDemandMask.tableBudget n (lookupBudget n 1+4) := by
  constructor
  · apply Vector.ext
    intro u hu
    apply Vector.ext
    intro v hv
    let e : Edge n := (⟨u,hu⟩,⟨v,hv⟩)
    have observed := MeasuredDirectDemandMask.table_cell
      (fun a b => readSupport (prepareSupports masks source).1 i (a,b)) e.1 e.2
    change (reshapeSupport (n := n) (prepareSupports masks source).1 i).1[u][v] = _
    rw [show (reshapeSupport (n := n) (prepareSupports masks source).1 i).1[u][v] =
      (readSupport (prepareSupports masks source).1 i e).1 from observed]
    rw [(readSupport_spec masks source i e).1]
    simp [DirectDemandWire.mask,StoredCorridorCutMask.mem_toCut,e]
  · exact MeasuredDirectDemandMask.table_paid _ (fun u v => (readSupport_spec masks source i (u,v)).2)


def upperSupportCost {R : Type*} [Semiring R] (n s : R) : R :=
  let slots := n*n
  let width := slots+1
  let heap := AddressedVectorSetup.heapBudget slots width 1
  let oneRead := (1*(rowAddress n+3)+2)+1*(AddressedVectorRead.budget heap width+8)+8+4
  let prep := (slots*10+(slots^2+15*slots+2)+AddressedVectorSetup.packBudget slots width 1+4) +
    cacheCost heap+4
  (s*prep+(s^2+15*s+2))+ s*MeasuredDirectDemandMask.tableBudget n oneRead+slots*(s*oneRead)

theorem upperSupportCost_eq (n s : Nat) :
    upperSupportCost n s = supportPrepareBudget n s +
      s*MeasuredDirectDemandMask.tableBudget n (lookupBudget n 1+4)+n*n*(s*(lookupBudget n 1+4)) := rfl

theorem upperSupportCost_eval (n s : Polynomial Nat) (span : Nat) :
    (upperSupportCost n s).eval span = upperSupportCost (n.eval span) (s.eval span) := by
  simp [upperSupportCost,rowAddress,trimming,AddressedVectorSetup.heapBudget,AddressedVectorSetup.packBudget,
    AddressedVectorRead.keyBudget,AddressedVectorRead.budget_eval,cacheCost,
    MachineNaturalProduct.budget_eval,MachineNaturalSum.budget_eval,AddressedWordOutput.budget_eval,
    MeasuredDirectDemandMask.tableBudget,BinaryArrayBatch.childCeiling]

theorem upperSupportCost_mono {n s cap : Nat} (dims : n ≤ cap) (supports : s ≤ cap) :
    upperSupportCost n s ≤ upperSupportCost cap cap := by
  unfold upperSupportCost rowAddress trimming MachineNaturalProduct.budget MachineNaturalProduct.fuel
    MachineNaturalSum.budget MachineNaturalSum.fuel AddressedWordOutput.budget
    AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.budget
    AddressedVectorRead.keyBudget cacheCost MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
  dsimp only
  gcongr


/-- Prepare a literal word table and pay once for the native lookup cache. -/
def prepareWordCache {n : Nat} (entries : Vector Bits n) (source : Bits) : CachedMask :=
  let installed := AddressedVectorSetup.pack (0 : Fin 1) [] entries source
  let before := installed.1
  let cache := installCache CachedReferenceHeap.empty before.heap
  ⟨⟨cache.1,before.next,before.registers,before.stack,before.pc,before.source⟩,
    installed.2+cache.2+4⟩

private theorem prepareWordCache_value {n : Nat} (entries : Vector Bits n) (source : Bits) :
    (prepareWordCache entries source).cache =
      FastState.ofReference (AddressedVectorSetup.pack (0 : Fin 1) [] entries source).1 := by
  simp only [prepareWordCache,installCache_value]
  rfl

def wordCachePrepBudget {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedVectorSetup.packBudget n (n+1) width +
    cacheCost (AddressedVectorSetup.heapBudget n (n+1) width)+4

theorem prepareWordCache_paid {n width : Nat} (entries : Vector Bits n) (source : Bits)
    (words : ∀ i : Fin n, entries[i.val].length ≤ width) :
    (prepareWordCache entries source).operations ≤ wordCachePrepBudget n width := by
  let initial := AddressedVectorSetup.pack (0 : Fin 1) [] entries source
  let h := initial.1.heap.length
  let H := AddressedVectorSetup.heapBudget n (n+1) width
  have indexWidth : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨_,_,_,_,_,fits,_,_,heapCap,prep⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] entries source (B := n+1) (by simp) indexWidth words
  have bounds : Heap.Bounded h initial.1.heap := fits.2.2.2.1
  have fitsLength : CachedReferenceHeap.empty.cells.size+initial.1.heap.length ≤ h := by
    simp [h,CachedReferenceHeap.empty]
  have increment := installCache_paid CachedReferenceHeap.empty initial.1.heap
    (cap := h) (width := h) (by simp [Heap.Bounded,CachedReferenceHeap.empty]) bounds fitsLength
  have hBound : h ≤ H := heapCap
  have total : (installCache CachedReferenceHeap.empty initial.1.heap).2 ≤ cacheCost H := by
    apply increment.trans
    change cacheCost h ≤ cacheCost H
    unfold cacheCost
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add prep total) 4

def lookupWordCache {n : Nat} (ready : CachedMask) (indices : List (Fin n)) : Option (List Bits × Nat) :=
  readManyFromCache ready.cache .r1 [] indices

def wordCacheLookupBudget {R : Type*} [Semiring R] (n count width : R) : R :=
  count*(AddressedVectorRead.budget (AddressedVectorSetup.heapBudget n (n+1) width) (n+1)+8)+4

theorem lookupWordCache_spec {n width : Nat} (entries : Vector Bits n) (source : Bits)
    (indices : List (Fin n)) (words : ∀ i : Fin n, entries[i.val].length ≤ width) :
    ∃ fee ≤ wordCacheLookupBudget n indices.length width,
      lookupWordCache (prepareWordCache entries source) indices = some (indices.map (fun i => entries[i.val]),fee) := by
  let initial := AddressedVectorSetup.pack (0 : Fin 1) [] entries source
  have widthBound : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨stored,reference,related,layout,_,fits,trie,_,heapCap,_⟩ :=
    AddressedVectorSetup.pack_spec (0 : Fin 1) [] entries source (B := n+1) (by simp) widthBound words
  have nBound : n.size ≤ n+1 := (Nat.size_le_size (Nat.le_succ n)).trans widthBound
  have held : PayloadTrieReadProgram.Trie (eraseState initial.1).heap
      ((eraseState initial.1).registers.get .r1) stored.tree := trie
  obtain ⟨fee,paid,ran⟩ := AddressedVectorRead.readMany_spec
    initial.1 .r1 [] entries indices stored reference fits held related layout (by simp) nBound heapCap
  refine ⟨fee,paid,?_⟩
  simp only [lookupWordCache,prepareWordCache_value,readManyFromCache_eq,CachedReferenceExecution.freeze_ofReference]
  exact ran


def checkedEdgeIndexCost {R : Type*} [Semiring R] (n : R) : R := rowAddress n
theorem checkedEdgeIndexCost_nat (n : Nat) : checkedEdgeIndexCost n = MachineRowMajorMaskRead.budget n := rfl

theorem checkedEdgeIndexCost_eval (n : Polynomial Nat) (span : Nat) :
    (checkedEdgeIndexCost n).eval span = checkedEdgeIndexCost (n.eval span) := by
  simp [checkedEdgeIndexCost,rowAddress,trimming,MachineNaturalProduct.budget_eval,
    MachineNaturalSum.budget_eval,AddressedWordOutput.budget_eval]

theorem checkedEdgeIndexCost_mono {n cap : Nat} (dims : n ≤ cap) :
    checkedEdgeIndexCost n ≤ checkedEdgeIndexCost cap := by
  rw [checkedEdgeIndexCost_nat, checkedEdgeIndexCost_nat]
  exact MachineRowMajorMaskRead.budget_mono dims

end DirectedFlowCutGap.PhysicalCertificateMaskReads
