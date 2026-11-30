import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.BinaryArrayBatch
import DirectedFlowCutGap.BinaryVectorAccess

/-! Store each numerator and denominator as a separate word. The addressed
reader returns the original raw records, including their unreduced fields. -/
namespace DirectedFlowCutGap.AddressedRationalFields

open BinaryArithmetic ImmutableReferenceSimulation
open RawNonnegativeRational (Code)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

private def select (q : Code) (field : Fin 2) : ℕ := if field.val=0 then q.num else q.den

private def encode {n : ℕ} (entries : Vector Code n) (i : Fin (n*2)) : (Bits × ℕ) × ℕ :=
  let p : Fin n × Fin 2 := finProdFinEquiv.symm i
  let q := BinaryVectorAccess.read entries p.1
  let word := DirectNaturalView.encode (select q.1 p.2)
  ((word.1,0),q.2+word.2+12)

private theorem encode_value {n : ℕ} (entries : Vector Code n) (i : Fin (n*2)) :
    (encode entries i).1=(let p := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm i
      ((select entries[p.1.val] p.2).bits,0)) := by
  simp only [encode,BinaryVectorAccess.read_value,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits]

private def encodeBudget {R : Type*} [Semiring R] (n b : R) : R :=
  BinaryVectorAccess.budget n+16*(b+2)^2+12

private theorem encode_bounds {n b : ℕ} (entries : Vector Code n)
    (fits : ∀ i : Fin n, entries[i.val].Bounded b) (i : Fin (n*2)) :
    (encode entries i).1.1.length ≤ b+1 ∧ (encode entries i).2 ≤ encodeBudget n b := by
  let p : Fin n × Fin 2 := finProdFinEquiv.symm i
  let q := BinaryVectorAccess.read entries p.1
  have bounds := Code.bounded_bits (fits p.1)
  have limb : (select q.1 p.2).size ≤ b+1 := by
    simp only [q,BinaryVectorAccess.read_value,select]
    split
    · exact bounds.1
    · exact bounds.2
  have read := BinaryVectorAccess.read_paid entries p.1 (BinaryNaturalOperations.size_le_self n)
  have enc : (DirectNaturalView.encode (select q.1 p.2)).2 ≤ 16*(b+2)^2 := by
    rw [DirectNaturalView.encode_eq]
    have width : (select q.1 p.2).size+1 ≤ b+2 := by omega
    exact (BinaryNaturalView.encode_paid _).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left width 2))
  constructor
  · change (DirectNaturalView.encode (select q.1 p.2)).1.length ≤ b+1
    simpa only [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using limb
  · change q.2+(DirectNaturalView.encode (select q.1 p.2)).2+12 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add read enc) 12

private def indices {n : ℕ} (points : List (Fin n)) : List (Fin (n*2)) :=
  points.flatMap fun i => [finProdFinEquiv (i,0),finProdFinEquiv (i,1)]

private theorem indices_length {n : ℕ} (points : List (Fin n)) : (indices points).length=2*points.length := by
  induction points with
  | nil => rfl
  | cons i rest ih =>
    change (finProdFinEquiv (i,(0 : Fin 2))::finProdFinEquiv (i,(1 : Fin 2))::indices rest).length = _
    simp only [List.length_cons,ih]
    omega

private theorem expected {n : ℕ} (entries : Vector Code n) (points : List (Fin n)) :
    (indices points).map (fun j => ((runWithChildWork (encode entries)).1.1)[j.val]) =
      points.flatMap (fun i => [entries[i.val].num.bits,entries[i.val].den.bits]) := by
  induction points with
  | nil => rfl
  | cons i rest ih =>
    change ((runWithChildWork (encode entries)).1.1)[(finProdFinEquiv (i,(0 : Fin 2))).val]::
      ((runWithChildWork (encode entries)).1.1)[(finProdFinEquiv (i,(1 : Fin 2))).val]::
      (indices rest).map (fun j => ((runWithChildWork (encode entries)).1.1)[j.val]) = _
    rw [ih]
    simp only [runWithChildWork_value,Vector.getElem_ofFn,encode_value]
    let a : Fin (n*2) := finProdFinEquiv (i,0)
    let b : Fin (n*2) := finProdFinEquiv (i,1)
    let word (j : Fin (n*2)) := (let p := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm j
      (select entries[p.1.val] p.2).bits)
    change word a::word b::_ = _
    simp only [word,a,b,Equiv.symm_apply_apply,select]
    rfl

private def decode : List Bits → Option (List Code × ℕ)
  | [] => some ([],4)
  | numerator::denominator::rest =>
    let n := DirectNaturalView.decode numerator
    let d := DirectNaturalView.decode denominator
    if positive : 0<d.1 then
      (decode rest).map fun previous => (⟨n.1,d.1,positive⟩::previous.1,n.2+d.2+previous.2+12)
    else none
  | [_] => none

private def decodeBudget {R : Type*} [Semiring R] (b : R) : R := 2*(16*(b+2)^2)+12

private theorem decoded {n b : ℕ} (entries : Vector Code n) (points : List (Fin n))
    (fits : ∀ i : Fin n, entries[i.val].Bounded b) :
    ∃ fee ≤ points.length*decodeBudget b+4,
      decode (points.flatMap (fun i => [entries[i.val].num.bits,entries[i.val].den.bits])) =
        some (points.map (fun i => entries[i.val]),fee) := by
  induction points with
  | nil => exact ⟨4,by simp,rfl⟩
  | cons i rest ih =>
    obtain ⟨fee,bounded,old⟩ := ih
    let q := entries[i.val]
    let a := DirectNaturalView.decode q.num.bits
    let d := DirectNaturalView.decode q.den.bits
    have num : a.1=q.num := by simp [a,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,value_bits]
    have den : d.1=q.den := by simp [d,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,value_bits]
    have positive : 0<d.1 := by rw [den]; exact q.positive_den
    have width := Code.bounded_bits (fits i)
    have paid (word : Bits) (length : word.length ≤ b+1) : (DirectNaturalView.decode word).2 ≤ 16*(b+2)^2 := by
      rw [DirectNaturalView.decode_eq]
      have limit : word.length+1 ≤ b+2 := by omega
      exact (BinaryNaturalView.decode_paid word).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left limit 2))
    have paidNum : a.2 ≤ 16*(b+2)^2 := paid q.num.bits (by simpa only [Nat.size_eq_bits_len] using width.1)
    have paidDen : d.2 ≤ 16*(b+2)^2 := paid q.den.bits (by simpa only [Nat.size_eq_bits_len] using width.2)
    refine ⟨a.2+d.2+fee+12,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold decodeBudget at *
      omega
    · change (if h : 0<d.1 then (decode (rest.flatMap (fun i => [entries[i.val].num.bits,entries[i.val].den.bits]))).map
        (fun row => (⟨a.1,d.1,h⟩::row.1,a.2+d.2+row.2+12)) else none) =
          some (q::rest.map (fun i => entries[i.val]),a.2+d.2+fee+12)
      simp only [old,Option.map_some,num,den,dite_eq_left q.positive_den]

structure Readback where
  codes : List Code
  state : BitState 1
  operations : ℕ

def gather {n : ℕ} (entries : Vector Code n) (points : List (Fin n)) (source : Bits) : Option Readback := do
  let encoded := runWithChildWork (encode entries)
  let reached ← AddressedVectorSetup.gather [] encoded.1.1 (indices points) source
  let decoded ← decode reached.words
  return ⟨decoded.1,reached.state,encoded.2+reached.operations+decoded.2+24*points.length+8⟩

def budget {R : Type*} [Semiring R] (n count b : R) : R :=
  childCeiling (n*2) 0 (encodeBudget n b)+AddressedVectorSetup.gatherBudget (n*2) (2*count) (n*2+1) (b+1)+
    (count*decodeBudget b+4)+24*count+8

set_option maxHeartbeats 650000 in
theorem gather_spec {n b : ℕ} (entries : Vector Code n) (points : List (Fin n)) (source : Bits)
    (fits : ∀ i : Fin n, entries[i.val].Bounded b) :
    ∃ out, gather entries points source=some out ∧ out.codes=points.map (fun i => entries[i.val]) ∧
      out.state.source=source ∧ out.operations ≤ budget n points.length b := by
  let encoded := runWithChildWork (encode entries)
  have widths (i : Fin (n*2)) : (encoded.1.1[i.val]'i.isLt).length ≤ b+1 := by
    have table : encoded.1.1=Vector.ofFn (fun (j : Fin (n*2)) => (encode entries j).1.1) :=
      congrArg Prod.fst (runWithChildWork_value (encode entries))
    rw [table]
    rw [Vector.getElem_ofFn]
    exact (encode_bounds entries fits i).1
  have encodeFee : encoded.2 ≤ childCeiling (n*2) 0 (encodeBudget n b) :=
    (runWithChildWork_paid (cap:=0) (childCap:=encodeBudget n b) (encode entries)
      (fun _ => le_rfl) (fun i => (encode_bounds entries fits i).2)).trans (childBudget_le _ _ _)
  obtain ⟨reached,ran,read,tape,paid⟩ := AddressedVectorSetup.gather_spec [] encoded.1.1 (indices points)
    source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) widths
  have contents := read.trans (expected entries points)
  obtain ⟨fee,bounded,finished⟩ := decoded entries points fits
  rw [indices_length] at paid
  refine ⟨⟨points.map (fun i => entries[i.val]),reached.state,encoded.2+reached.operations+fee+24*points.length+8⟩,
    ?_,rfl,tape,?_⟩
  · simp [gather,encoded,ran,contents,finished,Bind.bind]
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add encodeFee paid) bounded) _) _

theorem budget_eval (n count b : Polynomial ℕ) (x : ℕ) :
    (budget n count b).eval x=budget (n.eval x) (count.eval x) (b.eval x) := by
  simp [budget,childCeiling,encodeBudget,decodeBudget,BinaryVectorAccess.budget,AddressedVectorSetup.gatherBudget_eval]

theorem budget_mono {n N count C b B : ℕ} (ns : n ≤ N) (cs : count ≤ C) (bs : b ≤ B) :
    budget n count b ≤ budget N C B := by
  dsimp only [budget,childCeiling,encodeBudget,decodeBudget,BinaryVectorAccess.budget,
    AddressedVectorSetup.gatherBudget,AddressedVectorSetup.packBudget,AddressedVectorSetup.heapBudget,
    AddressedVectorRead.budget,AddressedVectorRead.keyBudget]
  gcongr

def readVector {n k : ℕ} (entries : Vector Code n) (labels : Vector (Fin n) k) : Vector Code k × ℕ :=
  match gather entries labels.toList [] with
  | none => (Vector.replicate k Code.zero,0)
  | some reached =>
    (Vector.ofFn (fun i => reached.codes[i.val]?.getD Code.zero),reached.operations+8*k+4)

theorem readVector_spec {n k b : ℕ} (entries : Vector Code n) (labels : Vector (Fin n) k)
    (fits : ∀ i : Fin n, entries[i.val].Bounded b) :
    ∃ fee ≤ budget n k b+8*k+4,
      readVector entries labels=(Vector.ofFn (fun i => entries[labels[i.val].val]),fee) := by
  obtain ⟨out,ran,codes,_,paid⟩ := gather_spec entries labels.toList [] fits
  refine ⟨out.operations+8*k+4,Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _,?_⟩
  · simpa only [Vector.length_toList] using paid
  · simp only [readVector,ran,Prod.mk.injEq,and_true,codes]
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn,List.getElem?_map,Vector.getElem?_toList,Vector.getElem?_eq_getElem hi,Option.map_some,
      Option.getD_some]

theorem exists_fits {n : ℕ} (entries : Vector Code n) : ∃ b : ℕ, ∀ i : Fin n, entries[i.val].Bounded b := by
  let width (i : Fin n) := max entries[i.val].num.size entries[i.val].den.size
  let cap := (Finset.univ : Finset (Fin n)).sup width
  refine ⟨cap,?_⟩
  intro i
  have covered : width i ≤ cap := Finset.le_sup (f:=width) (Finset.mem_univ i)
  exact ⟨(BinaryNaturalOperations.ofNat_fit ((le_max_left _ _).trans covered)).1,
    (BinaryNaturalOperations.ofNat_fit ((le_max_right _ _).trans covered)).1⟩

end DirectedFlowCutGap.AddressedRationalFields
