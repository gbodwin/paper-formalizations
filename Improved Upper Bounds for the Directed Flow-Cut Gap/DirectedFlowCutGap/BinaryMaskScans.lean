import DirectedFlowCutGap.BinaryIndexList
import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.BinaryNaturalOperations
import DirectedFlowCutGap.EncodedPreparationOutput

/-! Measure the actual two reads and label comparison of each visited
index in the port and full-fiber mask scans. The earlier fees are retained. -/
namespace DirectedFlowCutGap.BinaryMaskScans

open BinaryArithmetic EncodedUnitCostReplication
open EncodedUnitCostPreparation (Prepared)
open EncodedPortPreparation (encodePort)

private def equalNatural (a b : ℕ) : Bool × ℕ :=
  let left := BinaryNaturalView.encode a
  let right := BinaryNaturalView.encode b
  let compared := BinaryArithmetic.compare left.1 right.1
  (compared.equal,left.2+right.2+compared.steps+2)

private theorem equal_value (a b : ℕ) : (equalNatural a b).1=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  unfold equalNatural
  dsimp only
  rw [(compare_spec _ _).2.1,BinaryNaturalView.encode_value,BinaryNaturalView.encode_value,decide_eq_true_eq]

private def compareBudget {R : Type*} [Semiring R] (B : R) : R := 32*(B+1)^2+16*(B+1)+2

private theorem equal_paid {a b B : ℕ} (ha : a.size≤B) (hb : b.size≤B) :
    (equalNatural a b).2 ≤ compareBudget B := by
  have left : (BinaryNaturalView.encode a).2 ≤ 16*(B+1)^2 := (BinaryNaturalView.encode_paid a).trans (by gcongr)
  have right : (BinaryNaturalView.encode b).2 ≤ 16*(B+1)^2 := (BinaryNaturalView.encode_paid b).trans (by gcongr)
  have compareBound := (compare_spec (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).2.2
  rw [BinaryNaturalView.encode_bits a,BinaryNaturalView.encode_bits b,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at compareBound
  have steps := compareBound.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (max_le ha hb) 1))
  have budget : 16*(B+1)^2+16*(B+1)^2=32*(B+1)^2 := by ring
  change (BinaryNaturalView.encode a).2+(BinaryNaturalView.encode b).2+
    (BinaryArithmetic.compare (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).steps+2 ≤ compareBudget B
  unfold compareBudget
  rw [BinaryNaturalView.encode_bits a,BinaryNaturalView.encode_bits b]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add left right) steps) 2)
  simp only [budget,le_refl]

private def scan {A : Type} (start : Bool) (merge : Bool → Bool → Bool)
    (per : ℕ) (test : A → Bool × ℕ) : List A → (Bool × ℕ) × ℕ
  | [] => ((start,1),1)
  | i::is =>
    let later := scan start merge per test is
    let current := test i
    let fee := BinaryNaturalOperations.add later.1.2 per
    ((merge current.1 later.1.1,fee.1),later.2+current.2+fee.2+6)

private theorem scan_legacy {A : Type} (start : Bool) (merge : Bool → Bool → Bool)
    (per : ℕ) (test : A → Bool × ℕ) (indices : List A) :
    (scan start merge per test indices).1.2=indices.length*per+1 := by
  induction indices with
  | nil => simp [scan]
  | cons i is ih =>
    simp only [scan,BinaryNaturalOperations.add_value,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem scan_paid {A : Type} (start : Bool) (merge : Bool → Bool → Bool)
    (per : ℕ) (test : A → Bool × ℕ) (indices : List A) {N B cap : ℕ}
    (count : indices.length≤N) (word : (N*per+1).size≤B) (step : per.size≤B)
    (bounded : ∀ i, (test i).2≤cap) :
    (scan start merge per test indices).2 ≤ indices.length*(cap+BinaryRawRational.budget B+10)+1 := by
  induction indices with
  | nil => simp [scan]
  | cons i is ih =>
    have shorter : is.length≤N := by simp only [List.length_cons] at count; omega
    have paid := ih shorter
    have fits : (scan start merge per test is).1.2.size≤B := by
      rw [scan_legacy]
      exact (Nat.size_le_size (Nat.add_le_add_right (Nat.mul_le_mul_right _ shorter) 1)).trans word
    have addition := BinaryNaturalOperations.add_paid fits step
    have current := bounded i
    simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def coreTest {A : Type} {n N : ℕ} (ports : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (v : Fin n) (i : Fin N) : Bool × ℕ :=
  let bit := BinaryVectorAccess.read selected i
  let label := BinaryVectorAccess.read ports i
  let same := equalNatural (key label.1).val (encodePort (TerminalPorts.core v)).val
  (bit.1 && same.1,bit.2+label.2+same.2+4)

private def fiberTest {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (selected : Vector Bool N)
    (v : Fin m) (i : Fin N) : Bool × ℕ :=
  let bit := BinaryVectorAccess.read selected i
  let label := BinaryVectorAccess.read labels i
  let same := equalNatural label.1.1.val v.val
  (!same.1 || bit.1,bit.2+label.2+same.2+4)

def coreFromLabels {A : Type} {n N : ℕ} (ports : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (v : Fin n) (indices : List (Fin N)) : (Bool × ℕ) × ℕ :=
  scan false Bool.or 20 (coreTest ports key selected v) indices

def core {n : ℕ} (out : Prepared n) (selected : Vector Bool out.size) (v : Fin n) (indices : List (Fin out.size)) :
    (Bool × ℕ) × ℕ := coreFromLabels out.ports id selected v indices

def fiber {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (selected : Vector Bool N)
    (v : Fin m) (indices : List (Fin N)) : (Bool × ℕ) × ℕ :=
  scan true Bool.and 9 (fiberTest labels selected v) indices

theorem coreFromLabels_value {A : Type} {n : ℕ} (out : Prepared n) (ports : Vector A out.size)
    (key : A → Fin (3*n)) (same : ∀ i : Fin out.size, key ports[i.val]=out.ports[i.val])
    (selected : Vector Bool out.size) (v : Fin n) (indices : List (Fin out.size)) :
    (coreFromLabels ports key selected v indices).1=out.coreScan selected v indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [coreFromLabels] at ih ⊢
    simp only [scan,coreTest,BinaryVectorAccess.read_value,same,equal_value,Fin.val_inj,
      BinaryNaturalOperations.add_value,ih,Prepared.coreScan]

theorem core_value {n : ℕ} (out : Prepared n) (selected : Vector Bool out.size) (v : Fin n)
    (indices : List (Fin out.size)) : (core out selected v indices).1=out.coreScan selected v indices :=
  coreFromLabels_value out out.ports id (fun _ => rfl) selected v indices

theorem coreFromLabels_fee {A : Type} {n N : ℕ} (ports : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (v : Fin n) (indices : List (Fin N)) :
    (coreFromLabels ports key selected v indices).1.2=20*indices.length+1 := by
  simpa only [coreFromLabels,Nat.mul_comm] using
    scan_legacy false Bool.or 20 (coreTest ports key selected v) indices

theorem fiber_value {m N : ℕ} (k : Vector ℕ m) (labels : Vector (Clone k) N)
    (selected : Vector Bool N) (v : Fin m) (indices : List (Fin N)) :
    (fiber labels selected v indices).1=fiberScan k labels selected v indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [fiber] at ih ⊢
    simp only [scan,fiberTest,BinaryVectorAccess.read_value,equal_value,Fin.val_inj,
      BinaryNaturalOperations.add_value,ih,fiberScan]
    by_cases same : (labels[i.val]).1=v <;> simp [same]


private def testBudget {R : Type*} [Semiring R] (B : R) : R :=
  2*BinaryVectorAccess.budget B+compareBudget B+4

def scanBudget {R : Type*} [Semiring R] (B : R) : R :=
  testBudget B+BinaryRawRational.budget B+10

@[gcongr] theorem scanBudget_mono {B C : ℕ} (width : B ≤ C) : scanBudget B ≤ scanBudget C := by
  unfold scanBudget testBudget compareBudget BinaryVectorAccess.budget BinaryRawRational.budget
  gcongr

theorem scanBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (scanBudget B).eval x=scanBudget (B.eval x) := by
  simp only [scanBudget,testBudget,compareBudget,BinaryVectorAccess.budget,BinaryRawRational.budget,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]

private theorem core_test_paid {A : Type} {n N B : ℕ} (ports : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (v : Fin n) (i : Fin N) (array : N.size≤B) (label : (3*n).size≤B) :
    (coreTest ports key selected v i).2 ≤ testBudget B := by
  have a := BinaryVectorAccess.read_paid selected i array
  have b := BinaryVectorAccess.read_paid ports i array
  let stored := key (BinaryVectorAccess.read ports i).1
  let want := encodePort (TerminalPorts.core v)
  have eq := equal_paid ((Nat.size_le_size stored.isLt.le).trans label)
    ((Nat.size_le_size want.isLt.le).trans label)
  unfold testBudget
  change (BinaryVectorAccess.read selected i).2+(BinaryVectorAccess.read ports i).2+
    (equalNatural stored.val want.val).2+4 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) eq) 4).trans_eq (by ring)

private theorem fiber_test_paid {m N B : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N)
    (selected : Vector Bool N) (v : Fin m) (i : Fin N) (array : N.size≤B) (label : m.size≤B) :
    (fiberTest labels selected v i).2 ≤ testBudget B := by
  have a := BinaryVectorAccess.read_paid selected i array
  have b := BinaryVectorAccess.read_paid labels i array
  let stored := (BinaryVectorAccess.read labels i).1.1
  have eq := equal_paid ((Nat.size_le_size stored.isLt.le).trans label)
    ((Nat.size_le_size v.isLt.le).trans label)
  unfold testBudget
  change (BinaryVectorAccess.read selected i).2+(BinaryVectorAccess.read labels i).2+
    (equalNatural stored.val v.val).2+4 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) eq) 4).trans_eq (by ring)

theorem coreFromLabels_paid {A : Type} {n N B : ℕ} (ports : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (v : Fin n) (indices : List (Fin N)) (count : indices.length≤N)
    (array : N.size≤B) (label : (3*n).size≤B) (fee : (N*20+1).size≤B)
    (step : (20 : ℕ).size≤B) :
    (coreFromLabels ports key selected v indices).2 ≤ indices.length*scanBudget B+1 :=
  scan_paid false Bool.or 20 (coreTest ports key selected v) indices count fee step
    (fun i => core_test_paid ports key selected v i array label)

theorem core_paid {n B : ℕ} (out : Prepared n) (selected : Vector Bool out.size)
    (v : Fin n) (indices : List (Fin out.size)) (count : indices.length≤out.size)
    (array : out.size.size≤B) (label : (3*n).size≤B) (fee : (out.size*20+1).size≤B)
    (step : (20 : ℕ).size≤B) :
    (core out selected v indices).2 ≤ indices.length*scanBudget B+1 :=
  coreFromLabels_paid out.ports id selected v indices count array label fee step

theorem fiber_paid {m N B : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (selected : Vector Bool N)
    (v : Fin m) (indices : List (Fin N)) (count : indices.length≤N) (array : N.size≤B) (label : m.size≤B)
    (fee : (N*9+1).size≤B) (step : (9 : ℕ).size≤B) :
    (fiber labels selected v indices).2 ≤ indices.length*scanBudget B+1 :=
  scan_paid true Bool.and 9 (fiberTest labels selected v) indices count fee step
    (fun i => fiber_test_paid labels selected v i array label)

private theorem scan_agrees {A : Type} (start : Bool) (merge : Bool → Bool → Bool) (per : ℕ)
    (next prior : A → Bool × ℕ) (same : ∀ i, (next i).1=(prior i).1) (indices : List A) :
    (scan start merge per next indices).1=(scan start merge per prior indices).1 := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp only [scan,same,ih]

private def readTest {N : ℕ} (combine : Bool → Bool → Bool)
    (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ) (target : ℕ) (i : Fin N) : Bool × ℕ :=
  let name := label i
  let bit := mask i
  let matchKey := equalNatural name.1 target
  (combine bit.1 matchKey.1,bit.2+name.2+matchKey.2+4)

def coreReading {n N : ℕ} (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (v : Fin n) (indices : List (Fin N)) : (Bool × ℕ) × ℕ :=
  scan false Bool.or 20 (readTest Bool.and label mask (encodePort (TerminalPorts.core v)).val) indices

def fiberReading {m N : ℕ} (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (v : Fin m) (indices : List (Fin N)) : (Bool × ℕ) × ℕ :=
  scan true Bool.and 9 (readTest (fun bit same => !same || bit) label mask v.val) indices

theorem coreReading_value {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n))
    (selected : Vector Bool N) (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (label_ok : ∀ i : Fin N, (label i).1=(key labels[i.val]).val)
    (mask_ok : ∀ i : Fin N, (mask i).1=selected[i.val]) (v : Fin n) (indices : List (Fin N)) :
    (coreReading label mask v indices).1=(coreFromLabels labels key selected v indices).1 := by
  apply scan_agrees
  intro i
  simp only [readTest,label_ok,mask_ok,coreTest,BinaryVectorAccess.read_value]

theorem fiberReading_value {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N)
    (selected : Vector Bool N) (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (label_ok : ∀ i : Fin N, (label i).1=labels[i.val].1.val)
    (mask_ok : ∀ i : Fin N, (mask i).1=selected[i.val]) (v : Fin m) (indices : List (Fin N)) :
    (fiberReading label mask v indices).1=(fiber labels selected v indices).1 := by
  apply scan_agrees
  intro i
  simp only [readTest,label_ok,mask_ok,fiberTest,BinaryVectorAccess.read_value]

def readScanBudget {R : Type*} [Semiring R] (B labels masks : R) : R :=
  masks+labels+compareBudget B+4+BinaryRawRational.budget B+10

private theorem readTest_paid {N B lc mc : ℕ} (combine : Bool → Bool → Bool)
    (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ) (target : ℕ)
    (label_width : ∀ i : Fin N, (label i).1.size ≤ B) (target_width : target.size ≤ B)
    (label_fee : ∀ i : Fin N, (label i).2 ≤ lc) (mask_fee : ∀ i : Fin N, (mask i).2 ≤ mc) (i : Fin N) :
    (readTest combine label mask target i).2 ≤ mc+lc+compareBudget B+4 := by
  have eq := equal_paid (label_width i) target_width
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (mask_fee i) (label_fee i)) eq) 4

theorem coreReading_paid {n N B lc mc : ℕ} (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (v : Fin n) (indices : List (Fin N)) (count : indices.length ≤ N)
    (label_width : ∀ i : Fin N, (label i).1.size ≤ B) (port_width : (3*n).size ≤ B)
    (label_fee : ∀ i : Fin N, (label i).2 ≤ lc) (mask_fee : ∀ i : Fin N, (mask i).2 ≤ mc)
    (fee : (N*20+1).size ≤ B) (step : (20 : ℕ).size ≤ B) :
    (coreReading label mask v indices).2 ≤ indices.length*readScanBudget B lc mc+1 := by
  let p := encodePort (TerminalPorts.core v)
  have key_width := (Nat.size_le_size p.isLt.le).trans port_width
  exact scan_paid false Bool.or 20 (readTest Bool.and label mask p.val) indices count fee step
    (readTest_paid Bool.and label mask p.val label_width key_width label_fee mask_fee)

theorem fiberReading_paid {m N B lc mc : ℕ} (label : Fin N → ℕ × ℕ) (mask : Fin N → Bool × ℕ)
    (v : Fin m) (indices : List (Fin N)) (count : indices.length ≤ N)
    (label_width : ∀ i : Fin N, (label i).1.size ≤ B) (m_width : m.size ≤ B)
    (label_fee : ∀ i : Fin N, (label i).2 ≤ lc) (mask_fee : ∀ i : Fin N, (mask i).2 ≤ mc)
    (fee : (N*9+1).size ≤ B) (step : (9 : ℕ).size ≤ B) :
    (fiberReading label mask v indices).2 ≤ indices.length*readScanBudget B lc mc+1 :=
  scan_paid true Bool.and 9 (readTest (fun bit same => !same || bit) label mask v.val) indices count fee step
    (readTest_paid (fun bit same => !same || bit) label mask v.val label_width
      ((Nat.size_le_size v.isLt.le).trans m_width) label_fee mask_fee)

theorem readScanBudget_mono {B C l l' r r' : ℕ} (width : B ≤ C) (labels : l ≤ l') (masks : r ≤ r') :
    readScanBudget B l r ≤ readScanBudget C l' r' := by
  unfold readScanBudget compareBudget BinaryRawRational.budget
  gcongr

theorem readScanBudget_eval (B labels masks : Polynomial ℕ) (x : ℕ) :
    (readScanBudget B labels masks).eval x=readScanBudget (B.eval x) (labels.eval x) (masks.eval x) := by
  simp only [readScanBudget,compareBudget,BinaryRawRational.budget,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]

end DirectedFlowCutGap.BinaryMaskScans
