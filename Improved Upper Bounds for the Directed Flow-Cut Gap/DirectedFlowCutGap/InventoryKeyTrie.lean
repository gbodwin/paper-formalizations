import DirectedFlowCutGap.MeasuredInventoryCompression

/-! An injective wire for binary count vectors and a measured binary
prefix trie. Insertion checks a key along one path and preserves other keys. -/
namespace DirectedFlowCutGap.InventoryKeyTrie

open BinaryArithmetic (Bits)

def encodeWord : Bits → Bits → Bits
  | [], suffix => false::suffix
  | bit::rest, suffix => true::bit::encodeWord rest suffix

theorem encodeWord_injective {left right tailLeft tailRight : Bits}
    (same : encodeWord left tailLeft = encodeWord right tailRight) :
    left = right ∧ tailLeft = tailRight := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,(List.cons.inj same).2⟩
    | cons head rest => simp [encodeWord] at same
  | cons head rest ih =>
    cases right with
    | nil => simp [encodeWord] at same
    | cons first remaining =>
      have both := List.cons.inj (List.cons.inj same).2
      obtain ⟨words,tails⟩ := ih both.2
      exact ⟨by rw [both.1,words],tails⟩

def encodeWords : List Bits → Bits
  | [] => []
  | first::rest => encodeWord first (encodeWords rest)

theorem encodeWords_injective : Function.Injective encodeWords := by
  intro left right same
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons first rest => cases first <;> simp [encodeWords,encodeWord] at same
  | cons first rest ih =>
    cases right with
    | nil => cases first <;> simp [encodeWords,encodeWord] at same
    | cons other tail =>
      obtain ⟨head,remaining⟩ := encodeWord_injective same
      rw [head,ih remaining]

def encode {k : Nat} (key : Vector Bits k) : Bits := encodeWords key.toList

theorem encode_injective {k : Nat} : Function.Injective (encode (k := k)) := by
  intro left right same
  exact Vector.toList_inj.mp (encodeWords_injective same)

theorem encodeWord_length (key suffix : Bits) : (encodeWord key suffix).length = 2*key.length+1+suffix.length := by
  induction key with
  | nil => simp [encodeWord,Nat.add_comm]
  | cons bit rest ih => simp only [encodeWord,List.length_cons,ih]; omega

theorem encodeWords_length_le (words : List Bits) (B : Nat) (fits : ∀ word ∈ words, word.length ≤ B) :
    (encodeWords words).length ≤ words.length*(2*B+1) := by
  induction words with
  | nil => simp [encodeWords]
  | cons word rest ih =>
    simp only [encodeWords,encodeWord_length,List.length_cons,Nat.add_mul,one_mul]
    have head := fits word List.mem_cons_self
    have tail := ih (fun key member => fits key (List.mem_cons_of_mem _ member))
    omega

theorem encode_length_le {k B : Nat} (key : Vector Bits k)
    (fits : ∀ i : Fin k, key[i.val].length ≤ B) : (encode key).length ≤ k*(2*B+1) := by
  have bound := encodeWords_length_le key.toList B fun word member => by
    obtain ⟨i,lt,read⟩ := List.mem_iff_getElem.mp member
    have inVector : i < k := by simpa only [Vector.length_toList] using lt
    have fit := fits ⟨i,inVector⟩
    have keyRead : key[i] = word := by simpa only [Vector.getElem_toList] using read
    simpa only [keyRead] using fit
  simpa only [encode,Vector.length_toList] using bound

inductive Bank where
  | empty
  | node (terminal : Bool) (zero one : Bank)

def seen : Bank → Bits → Bool
  | .empty, _ => false
  | .node terminal _ _, [] => terminal
  | .node _ zero one, bit::rest => seen (if bit then one else zero) rest

def insert : Bits → Bank → Bool × Bank × Nat
  | [], .empty => (false,.node true .empty .empty,1)
  | [], .node found zero one => (found,.node true zero one,1)
  | false::rest, .empty =>
    let prior := insert rest .empty
    (prior.1,.node false prior.2.1 .empty,prior.2.2+1)
  | true::rest, .empty =>
    let prior := insert rest .empty
    (prior.1,.node false .empty prior.2.1,prior.2.2+1)
  | false::rest, .node found zero one =>
    let prior := insert rest zero
    (prior.1,.node found prior.2.1 one,prior.2.2+1)
  | true::rest, .node found zero one =>
    let prior := insert rest one
    (prior.1,.node found zero prior.2.1,prior.2.2+1)

theorem insert_hit (bank : Bank) (path : Bits) :
    (insert path bank).1 = seen bank path := by
  induction path generalizing bank with
  | nil => cases bank <;> rfl
  | cons bit tail ih => cases bank <;> cases bit <;> simp only [insert,seen,ih,Bool.false_eq_true,ite_false,ite_true]

theorem insert_seen (bank : Bank) (path query : Bits) :
    seen (insert path bank).2.1 query = (decide (query = path) || seen bank query) := by
  induction path generalizing bank query with
  | nil =>
    cases bank <;> cases query
    all_goals simp [insert,seen]
  | cons bit rest ih =>
    cases query with
    | nil => cases bit <;> cases bank <;> simp [insert,seen]
    | cons queryBit queryRest => cases bit <;> cases queryBit <;> cases bank <;> simp [insert,seen,ih]

theorem insert_steps (bank : Bank) (path : Bits) : (insert path bank).2.2 = path.length+1 := by
  induction path generalizing bank with
  | nil => cases bank <;> rfl
  | cons bit rest ih => cases bank <;> cases bit <;> simp only [insert,ih,List.length_cons]

abbrev Row (C : Type) (k : Nat) := Vector Bits k × List C

structure Result (C : Type) (k : Nat) where
  bank : Bank
  kept : List (Row C k)
  work : Nat

def retain {C : Type} {k : Nat} : List (Row C k) → Result C k
  | [] => ⟨.empty,[],0⟩
  | row::tail =>
    let previous := retain tail
    let path := encode row.1
    let updated := insert path previous.bank
    let kept := if updated.1 then previous.kept else row::previous.kept
    ⟨updated.2.1,kept,previous.work+2*path.length+updated.2.2+1⟩

theorem retain_seen {C : Type} {k : Nat} (rows : List (Row C k)) (query : Vector Bits k) :
    seen (retain rows).bank (encode query) = true ↔ ∃ row ∈ rows, row.1 = query := by
  induction rows with
  | nil => simp [retain,seen]
  | cons row rest ih =>
    simp only [retain,insert_seen,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,
      or_and_right,exists_or]
    have exactKey : encode query = encode row.1 ↔ query = row.1 :=
      ⟨fun equal => encode_injective equal,congrArg encode⟩
    rw [exactKey]
    constructor
    · rintro (matchKey | stored)
      · exact Or.inl ⟨row,rfl,matchKey.symm⟩
      · exact Or.inr stored
    · rintro (⟨found,rfl,matchKey⟩ | stored)
      · exact Or.inl matchKey.symm
      · exact Or.inr stored

theorem retain_steps_le {C : Type} {k B : Nat} (rows : List (Row C k))
    (fits : ∀ row ∈ rows, ∀ i : Fin k, row.1[i.val].length ≤ B) :
    (retain rows).work ≤ rows.length*(3*k*(2*B+1)+2) := by
  induction rows with
  | nil => simp [retain]
  | cons row tail ih =>
    simp only [retain,insert_steps,List.length_cons,Nat.add_mul,one_mul]
    have tailBound := ih (fun found member => fits found (List.mem_cons_of_mem _ member))
    have path := encode_length_le row.1 (fits row List.mem_cons_self)
    have product : 3*k*(2*B+1) = 3*(k*(2*B+1)) := by rw [Nat.mul_assoc]
    rw [product] at tailBound ⊢
    omega

private theorem equal_of_canonical {k : Nat} {left right : Vector Bits k}
    (leftCanonical : left = (left.map BinaryArithmetic.value).map Nat.bits)
    (rightCanonical : right = (right.map BinaryArithmetic.value).map Nat.bits)
    (observed : left.map BinaryArithmetic.value = right.map BinaryArithmetic.value) : left = right := by
  exact leftCanonical.trans ((congrArg (fun key => key.map Nat.bits) observed).trans rightCanonical.symm)

theorem retain_value {C : Type} {k B : Nat} (rows : List (Row C k))
    (fits : ∀ row ∈ rows, ∀ i : Fin k, row.1[i.val].length ≤ B)
    (canonical : ∀ row ∈ rows, row.1 = (row.1.map BinaryArithmetic.value).map Nat.bits) :
    (retain rows).kept = (MeasuredInventoryCompression.retain rows).1 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have tailFits (entry : Row C k) (member : entry ∈ rest) :=
      fits entry (List.mem_cons_of_mem _ member)
    have tailCanonical (entry : Row C k) (member : entry ∈ rest) :=
      canonical entry (List.mem_cons_of_mem _ member)
    have original := (MeasuredInventoryCompression.retain_spec rest tailFits).1
    let keptRows := (MeasuredInventoryCompression.retain rest).1
    have compare := (MeasuredInventoryCompression.contains_spec row.1 keptRows
      (fits row List.mem_cons_self)
      (fun entry member => tailFits entry (MeasuredInventoryCompression.retain_subset rest member))).1
    have found :
        seen (retain rest).bank (encode row.1) = true ↔
          (MeasuredInventoryCompression.contains row.1 keptRows).1 = true := by
      rw [retain_seen,compare]
      constructor
      · rintro ⟨entry,listed,same⟩
        obtain ⟨kept,found,count⟩ := original entry listed
        exact ⟨kept,found,count.trans (congrArg (Vector.map BinaryArithmetic.value) same)⟩
      · rintro ⟨entry,kept,same⟩
        have listed := MeasuredInventoryCompression.retain_subset rest kept
        have exactKey := equal_of_canonical (tailCanonical entry listed) (canonical row List.mem_cons_self) same
        exact ⟨entry,listed,exactKey⟩
    have compareSame : seen (retain rest).bank (encode row.1) =
        (MeasuredInventoryCompression.contains row.1 keptRows).1 := Bool.eq_iff_iff.mpr found
    simp only [retain,MeasuredInventoryCompression.retain,insert_hit,compareSame,ih tailFits tailCanonical]
    rfl

end DirectedFlowCutGap.InventoryKeyTrie
