import DirectedFlowCutGap.MeasuredFactorRefutation
import DirectedFlowCutGap.EncodedVertexInput
import DirectedFlowCutGap.ChargedSourceTables

/-! Prefix wire for predecessor refutation trees with canonical split labels. -/
namespace DirectedFlowCutGap.RefutationTreeWire

open BinaryArithmetic (Bits value value_bits)
open EdgeFactorRefutation (Proof)
open RationalExactEdgeOracle (Edge)
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFactorRefutation (nodeCount)
open EncodedVertexInput (readWord readWord_prefix)

private def putLabel {n : Nat} (i : Fin n) : Bits :=
  SelfDelimitedWordProgram.encode i.val.bits

private def readLabel (n : Nat) (source : Bits) : Option (Fin n × Bits) := do
  let (bits,rest) ← readWord source
  let index := value bits
  if fit : index < n then
    if bits = index.bits then some (⟨index,fit⟩,rest) else none
  else none

private theorem readLabel_prefix {n : Nat} (i : Fin n) (rest : Bits) :
    readLabel n (putLabel i ++ rest) = some (i,rest) := by
  simp [readLabel,putLabel,readWord_prefix,value_bits,i.isLt]

def encode {n : Nat} : Proof n → Bits
  | .expensive => [false,false]
  | .impossible => [false,true]
  | .split (s,t) yes no => true :: (putLabel s ++ putLabel t ++ encode yes ++ encode no)

private def parseFuel {n : Nat} : Nat → Bits → Option (Proof n × Bits)
  | 0, _ => none
  | _+1, false :: false :: rest => some (.expensive,rest)
  | _+1, false :: true :: rest => some (.impossible,rest)
  | fuel+1, true :: source => do
    let (s,rest) ← readLabel n source
    let (t,rest) ← readLabel n rest
    let (yes,rest) ← parseFuel fuel rest
    let (no,rest) ← parseFuel fuel rest
    pure (.split (s,t) yes no,rest)
  | _+1, _ => none

def parse {n : Nat} (source : Bits) : Option (Proof n × Bits) :=
  parseFuel source.length source

theorem nodeCount_le_length {n : Nat} (tree : Proof n) : nodeCount tree ≤ (encode tree).length := by
  induction tree with
  | expensive => exact Nat.le_succ _
  | impossible => exact Nat.le_succ _
  | split e yes no ihYes ihNo =>
    obtain ⟨s,t⟩ := e
    simp only [nodeCount,encode,List.length_cons,List.length_append]
    omega

private theorem depth_lt_length {n : Nat} (tree : Proof n) : tree.depth < (encode tree).length := by
  induction tree with
  | expensive => exact Nat.zero_lt_succ _
  | impossible => exact Nat.zero_lt_succ _
  | split e yes no ihYes ihNo =>
    obtain ⟨s,t⟩ := e
    simp only [Proof.depth,encode,List.length_cons,List.length_append]
    omega

private theorem parseFuel_prefix {n : Nat} (tree : Proof n) (suffix : Bits) (fuel : Nat)
    (fit : tree.depth < fuel) : parseFuel fuel (encode tree ++ suffix) = some (tree,suffix) := by
  induction tree generalizing fuel suffix with
  | expensive => cases fuel <;> simp_all [encode,parseFuel,Proof.depth]
  | impossible => cases fuel <;> simp_all [encode,parseFuel,Proof.depth]
  | split e yes no ihYes ihNo =>
    obtain ⟨s,t⟩ := e
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [Proof.depth] at fit
      have y : yes.depth < fuel := (le_max_left yes.depth no.depth).trans_lt (by omega)
      have nn : no.depth < fuel := (le_max_right yes.depth no.depth).trans_lt (by omega)
      simp [encode,List.append_assoc,parseFuel,readLabel_prefix,ihYes _ _ y,ihNo _ _ nn]

theorem parse_prefix {n : Nat} (tree : Proof n) (suffix : Bits) :
    parse (encode tree ++ suffix) = some (tree,suffix) := by
  exact parseFuel_prefix tree suffix _ ((depth_lt_length tree).trans_le (by simp))

private theorem readWord_shape {source word rest : Bits} (found : readWord source = some (word,rest)) :
    source = SelfDelimitedWordProgram.encode word ++ rest := by
  induction word generalizing source with
  | nil =>
    cases source with
    | nil => simp [readWord] at found
    | cons flag tail =>
      cases flag with
      | false =>
        have same : tail = rest := by simpa [readWord] using found
        exact congrArg (List.cons false) same
      | true =>
        cases tail with
        | nil => simp [readWord] at found
        | cons item data =>
          obtain ⟨⟨received,suffix⟩,_,bad⟩ := Option.map_eq_some_iff.mp found
          change ((item :: received),suffix) = ([],rest) at bad
          simp at bad
  | cons bit word ih =>
    cases source with
    | nil => simp [readWord] at found
    | cons flag tail =>
      cases flag with
      | false => simp [readWord] at found
      | true =>
        cases tail with
        | nil => simp [readWord] at found
        | cons item data =>
          obtain ⟨⟨received,suffix⟩,read,bound⟩ := Option.map_eq_some_iff.mp found
          have same : (item = bit ∧ received = word) ∧ suffix = rest := by simpa using bound
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := same
          simp only [SelfDelimitedWordProgram.encode,List.cons_append,ih read]

private theorem readLabel_shape {n : Nat} {source : Bits} {i : Fin n} {rest : Bits}
    (found : readLabel n source = some (i,rest)) : source = putLabel i ++ rest := by
  unfold readLabel at found
  obtain ⟨⟨word,suffix⟩,read,accepted⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at accepted
  split at accepted
  · rename_i fit
    split at accepted
    · rename_i canonical
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
      rw [readWord_shape read,putLabel]
      exact congrArg (fun bits => SelfDelimitedWordProgram.encode bits ++ suffix) canonical
    · contradiction
  · contradiction

private theorem parseFuel_shape {n : Nat} {fuel : Nat} {source : Bits} {tree : Proof n} {suffix : Bits}
    (parsed : parseFuel fuel source = some (tree,suffix)) :
    source = encode tree ++ suffix := by
  induction fuel generalizing source tree suffix with
  | zero => simp [parseFuel] at parsed
  | succ fuel ih =>
    cases source with
    | nil => simp [parseFuel] at parsed
    | cons flag input =>
      cases flag with
      | false =>
        cases input with
        | nil => simp [parseFuel] at parsed
        | cons tag tail =>
          cases tag with
          | false =>
            change some (Proof.expensive,tail) = some (tree,suffix) at parsed
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
            rfl
          | true =>
            change some (Proof.impossible,tail) = some (tree,suffix) at parsed
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
            rfl
      | true =>
        simp only [parseFuel] at parsed
        obtain ⟨⟨s,afterS⟩,sourceS,readT⟩ := Option.bind_eq_some_iff.mp parsed
        dsimp only at readT
        obtain ⟨⟨t,afterT⟩,sourceT,readYes⟩ := Option.bind_eq_some_iff.mp readT
        dsimp only at readYes
        obtain ⟨⟨yes,afterYes⟩,sourceYes,readNo⟩ := Option.bind_eq_some_iff.mp readYes
        dsimp only at readNo
        obtain ⟨⟨no,rest⟩,sourceNo,fits⟩ := Option.bind_eq_some_iff.mp readNo
        change some (Proof.split (s,t) yes no,rest) = some (tree,suffix) at fits
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj fits)
        rw [readLabel_shape sourceS, readLabel_shape sourceT, ih sourceYes, ih sourceNo]
        simp [encode,List.append_assoc]

theorem parse_shape {n : Nat} {source : Bits} {tree : Proof n} {suffix : Bits}
    (parsed : parse source = some (tree,suffix)) : source = encode tree ++ suffix :=
  parseFuel_shape parsed

theorem parse_nodes {n : Nat} {source : Bits} {tree : Proof n} {suffix : Bits}
    (parsed : parse source = some (tree,suffix)) : nodeCount tree + suffix.length ≤ source.length := by
  rw [parse_shape parsed,List.length_append]
  exact Nat.add_le_add_right (nodeCount_le_length tree) _

/-- Decode the supplied predecessor tree and keep its exact unread suffix. -/
def verify {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cuts : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (prices : Edge n → Fraction)
    (source : Bits) : Option ((Bool × Nat) × Bits) := do
  let (tree,suffix) ← parse source
  pure (MeasuredFactorRefutation.checkLeast A w k cuts masses prices tree,suffix)

theorem verify_sound {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cuts : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (prices : Edge n → Fraction)
    {source suffix : Bits} {fee : Nat}
    (accepted : verify A w k cuts masses prices source = some ((true,fee),suffix)) :
    RationalInstanceEdgeFactor.least A w = k ∧
      ∃ tree : Proof n, source = encode tree ++ suffix ∧ nodeCount tree + suffix.length ≤ source.length := by
  obtain ⟨⟨tree,rest⟩,parsed,output⟩ := Option.bind_eq_some_iff.mp accepted
  change some (MeasuredFactorRefutation.checkLeast A w k cuts masses prices tree,rest) =
    some ((true,fee),suffix) at output
  obtain ⟨checked,rfl⟩ := Prod.mk.inj (Option.some.inj output)
  exact ⟨MeasuredFactorRefutation.checkLeast_sound A w k cuts masses prices tree
    (congrArg Prod.fst checked),⟨tree,parse_shape parsed,parse_nodes parsed⟩⟩

theorem verify_paid {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cuts : Fin s → Finset (Edge n)) (masses : Fin s → Fraction) (prices : Edge n → Fraction)
    {source suffix : Bits} {accepted : Bool} {fee : Nat}
    (parsed : verify A w k cuts masses prices source = some ((accepted,fee),suffix))
    (B : Nat) (positive : 1 ≤ B) (factorFits : k.bits.length ≤ B)
    (predecessorFits : (k-1).bits.length ≤ B)
    (weightFits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] B)
    (massFit : ∀ i, StoredBounded (masses i) B) (priceFits : ∀ e, StoredBounded (prices e) B) :
    fee ≤ BinaryCertificateGuard.scalarBudget n s B +
      MeasuredUpperCertificateGuard.structuralBudget n s B +
      MeasuredFactorRefutation.budget n B source.length + 4 := by
  obtain ⟨⟨tree,rest⟩,read,output⟩ := Option.bind_eq_some_iff.mp parsed
  change some (MeasuredFactorRefutation.checkLeast A w k cuts masses prices tree,rest) =
    some ((accepted,fee),suffix) at output
  obtain ⟨checked,rfl⟩ := Prod.mk.inj (Option.some.inj output)
  have steps := MeasuredFactorRefutation.checkLeast_paid A w k cuts masses prices tree B positive
    factorFits predecessorFits weightFits massFit priceFits
  rw [congrArg Prod.snd checked] at steps
  have bound := (Nat.le_add_right (nodeCount tree) rest.length).trans (parse_nodes read)
  have monotone : MeasuredFactorRefutation.budget n B (nodeCount tree) ≤
      MeasuredFactorRefutation.budget n B source.length := by
    unfold MeasuredFactorRefutation.budget
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _) _
  omega

open PhysicalCoverAccess (Read)
open ChargedSourceTables (word word_value)
open BinaryArithmetic (trim trim_spec normal_bits compare_spec)

private def equalWord : Bits → Bits → Bool × Nat
  | [], [] => (true,2)
  | [], _::_ | _::_, [] => (false,2)
  | a::as, b::bs =>
    if a = b then
      let later := equalWord as bs
      (later.1,later.2+4)
    else (false,4)

private theorem equalWord_spec (xs ys : Bits) :
    ((equalWord xs ys).1 = true ↔ xs = ys) ∧ (equalWord xs ys).2 ≤ 4*xs.length+2 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalWord]
  | cons a as ih =>
    cases ys with
    | nil => simp [equalWord]
    | cons b bs =>
      have next := ih bs
      by_cases h : a = b
      · simp only [equalWord,List.cons.injEq,h,true_and,ite_true,List.length_cons]
        exact ⟨next.1,by omega⟩
      · simp [equalWord,h]
        omega

private theorem word_paid (source : Bits) :
    (word source).2 + 2*((word source).1.map (fun r => r.2.length)).getD 0 ≤ 2*source.length+2 := by
  induction source using word.induct with
  | case1 tail => simp [word]; omega
  | case2 b tail ih =>
    cases found : (word tail).1 with
    | none => simp only [word,found,Option.map_none,Option.getD_none,List.length_cons] at *; omega
    | some fields =>
      obtain ⟨bits,rest⟩ := fields
      simp only [word,found,Option.map_some,Option.getD_some,List.length_cons] at *
      omega
  | case3 source noTag noData =>
    cases source with
    | nil => decide
    | cons b rest =>
      cases b with
      | false => exact (noTag rest rfl).elim
      | true =>
        cases rest with
        | nil => decide
        | cons b tail => exact (noData b tail rfl).elim

private theorem word_exact {source bits rest : Bits} (found : (word source).1 = some (bits,rest)) :
    source.length = 2*bits.length+1+rest.length := by
  rw [word_value] at found
  rw [readWord_shape found,List.length_append,SelfDelimitedWordProgram.encode_length]

private def paidLabel (n : Nat) (source : Bits) : Read (Fin n × Bits) :=
  let reached := word source
  match reached.1 with
  | none => (none,reached.2)
  | some (bits,rest) =>
    let canonical := trim bits
    let equal := equalWord bits canonical.1
    let bound := BinaryArithmetic.compare bits n.bits
    let steps := reached.2+canonical.2+equal.2+bound.steps+6
    if ok : bound.less = true then
      let fits : value bits < n := by simpa only [value_bits] using (compare_spec bits n.bits).1.mp ok
      (if equal.1 then some (⟨value bits,fits⟩,rest) else none,steps)
    else (none,steps)

private theorem paidLabel_value (n : Nat) (source : Bits) :
    (paidLabel n source).1 = readLabel n source := by
  rw [readLabel,← word_value]
  cases found : (word source).1 with
  | none => simp [paidLabel,found]
  | some result =>
    obtain ⟨bits,rest⟩ := result
    have bound : (BinaryArithmetic.compare bits n.bits).less = true ↔ value bits < n := by
      simpa only [value_bits] using (compare_spec bits n.bits).1
    have normal : (trim bits).1 = (value bits).bits := by
      rw [← (trim_spec bits).2.1]
      exact (normal_bits (trim_spec bits).1).symm
    have equal : (equalWord bits (trim bits).1).1 = true ↔ bits = (value bits).bits := by
      rw [(equalWord_spec bits (trim bits).1).1,normal]
    simp only [paidLabel,found,bound,equal]
    split <;> simp [*]

def parserRate (n : Nat) : Nat := 96*(n.bits.length+1)

private def unreadLength {A : Type} (r : Read (A × Bits)) : Nat :=
  (r.1.map fun a => a.2.length).getD 0

private theorem paidLabel_budget (n : Nat) (source : Bits) :
    (paidLabel n source).2 + parserRate n * unreadLength (paidLabel n source) ≤
      parserRate n * source.length + 2 := by
  have rate : 2 ≤ parserRate n := by unfold parserRate; omega
  have wp := word_paid source
  cases found : (word source).1 with
  | none =>
    simp only [paidLabel,found,unreadLength,Option.map_none,Option.getD_none,Nat.mul_zero,Nat.add_zero] at *
    exact wp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ rate) _)
  | some result =>
    obtain ⟨bits,rest⟩ := result
    have size := word_exact found
    have trimPaid := (trim_spec bits).2.2.2
    have samePaid := (equalWord_spec bits (trim bits).1).2
    have comparePaid := (compare_spec bits n.bits).2.2
    have tailWord : (word source).2 ≤ 2*(2*bits.length+1)+2 := by
      simp only [found,Option.map_some,Option.getD_some] at wp
      omega
    have compareCap : (BinaryArithmetic.compare bits n.bits).steps ≤ 16*(bits.length+n.bits.length+1) := by
      exact comparePaid.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _))
    have scalar :
        (word source).2+(trim bits).2+(equalWord bits (trim bits).1).2+(BinaryArithmetic.compare bits n.bits).steps+6
          ≤ parserRate n*(2*bits.length+1) := by
      unfold parserRate
      nlinarith
    have tailFits : unreadLength (paidLabel n source) ≤ rest.length := by
      simp only [paidLabel,found,unreadLength]
      split
      · split <;> simp
      · simp
    have sameFee : (paidLabel n source).2 =
        (word source).2+(trim bits).2+(equalWord bits (trim bits).1).2+(BinaryArithmetic.compare bits n.bits).steps+6 := by
      simp only [paidLabel,found]
      split <;> rfl
    have total := Nat.add_le_add (sameFee ▸ scalar) (Nat.mul_le_mul_left (parserRate n) tailFits)
    refine total.trans ?_
    rw [size,Nat.mul_add (parserRate n) (2*bits.length+1) rest.length]
    exact Nat.le_add_right _ _

private def paidFuel {n : Nat} : Nat → Bits → Read (Proof n × Bits)
  | 0, _ => (none,2)
  | _+1, false :: false :: rest => (some (.expensive,rest),4)
  | _+1, false :: true :: rest => (some (.impossible,rest),4)
  | fuel+1, true :: source =>
    let resumed := Read.bind (paidLabel n source) fun (s,afterS) =>
      Read.bind (paidLabel n afterS) fun (t,afterT) =>
        Read.bind (paidFuel fuel afterT) fun (yes,afterYes) =>
          Read.bind (paidFuel fuel afterYes) fun (no,rest) =>
            (pure (.split (s,t) yes no,rest) : Read (Proof n × Bits))
    (resumed.1,resumed.2+5)
  | _+1, _ => (none,2)

private theorem bind_value {A B : Type} (r : Read A) (k : A → Read B) :
    (Read.bind r k).1 = r.1.bind (fun a => (k a).1) :=
  Read.bind_value r k

private theorem paidFuel_value {n : Nat} (fuel : Nat) (source : Bits) :
    (paidFuel (n := n) fuel source).1 = parseFuel fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    cases source with
    | nil => rfl
    | cons tag input =>
      cases tag with
      | false => cases input with
        | nil => rfl
        | cons leaf tail => cases leaf <;> rfl
      | true =>
        simp only [paidFuel,parseFuel,bind_value,paidLabel_value,Read.pure_value,ih]
        rfl

private theorem bind_suffix_budget {A B : Type} {K firstExtra nextExtra : Nat} {source : Bits}
    (first : Read (A × Bits)) (next : A × Bits → Read (B × Bits))
    (firstPaid : first.2+K*unreadLength first ≤ K*source.length+firstExtra)
    (nextPaid : ∀ a, first.1 = some a →
      (next a).2+K*unreadLength (next a) ≤ K*a.2.length+nextExtra) :
    (Read.bind first next).2+K*unreadLength (Read.bind first next) ≤ K*source.length+firstExtra+nextExtra := by
  unfold Read.bind
  cases found : first.1 with
  | none =>
    simp only [unreadLength,found,Option.map_none,Option.getD_none,Nat.mul_zero,Nat.add_zero] at firstPaid ⊢
    exact firstPaid.trans (Nat.le_add_right _ _)
  | some pair =>
    have paid := nextPaid pair found
    simp only [unreadLength,found,Option.map_some,Option.getD_some] at firstPaid
    change first.2+(next pair).2+K*unreadLength (next pair) ≤ _
    omega

private theorem paidFuel_budget {n : Nat} (fuel : Nat) (source : Bits) :
    (paidFuel (n := n) fuel source).2+parserRate n*unreadLength (paidFuel (n := n) fuel source) ≤
      parserRate n*source.length+2 := by
  have rate : 96 ≤ parserRate n := by unfold parserRate; omega
  induction fuel generalizing source with
  | zero => simp [paidFuel,unreadLength]
  | succ fuel ih =>
    cases source with
    | nil => simp [paidFuel,unreadLength]
    | cons tag input =>
      cases tag with
      | false =>
        cases input with
        | nil => simp [paidFuel,unreadLength]
        | cons leaf tail =>
          cases leaf <;> simp only [paidFuel,unreadLength,Option.map_some,Option.getD_some,List.length_cons] <;>
            rw [show tail.length+1+1 = tail.length+2 by omega,Nat.mul_add] <;> omega
      | true =>
        let reader := Read.bind (paidLabel n input) fun (s,afterS) =>
          Read.bind (paidLabel n afterS) fun (t,afterT) =>
            Read.bind (paidFuel fuel afterT) fun (yes,afterYes) =>
              Read.bind (paidFuel fuel afterYes) fun (no,rest) =>
                (pure (.split (s,t) yes no,rest) : Read (Proof n × Bits))
        have reached : reader.2+parserRate n*unreadLength reader ≤ parserRate n*input.length+8 := by
          unfold reader
          apply bind_suffix_budget (nextExtra := 6) _ _ (paidLabel_budget n input)
          rintro ⟨s,afterS⟩ _
          apply bind_suffix_budget (nextExtra := 4) _ _ (paidLabel_budget n afterS)
          rintro ⟨t,afterT⟩ _
          apply bind_suffix_budget (nextExtra := 2) _ _ (ih afterT)
          rintro ⟨yes,afterYes⟩ _
          apply bind_suffix_budget (nextExtra := 0) _ _ (ih afterYes)
          rintro ⟨no,rest⟩ _
          simp [unreadLength]
        change reader.2+5+parserRate n*unreadLength reader ≤ parserRate n*(input.length+1)+2
        rw [Nat.mul_succ]
        omega

/-- Read the tree with recorded word scans and bounded label comparisons. -/
def parsePaid {n : Nat} (source : Bits) : Read (Proof n × Bits) :=
  paidFuel source.length source

theorem parsePaid_value {n : Nat} (source : Bits) :
    (parsePaid (n := n) source).1 = parse source :=
  paidFuel_value _ _

theorem parsePaid_budget {n : Nat} (source : Bits) :
    (parsePaid (n := n) source).2 ≤ parserRate n*source.length+2 :=
  (Nat.le_add_right _ _).trans (paidFuel_budget _ _)

theorem parsePaid_suffix_budget {n : Nat} {source rest : Bits} {tree : Proof n}
    (found : (parsePaid source).1 = some (tree,rest)) :
    (parsePaid (n := n) source).2+parserRate n*rest.length ≤ parserRate n*source.length+2 := by
  have paid := paidFuel_budget (n := n) source.length source
  change (parsePaid (n := n) source).2+parserRate n*unreadLength (parsePaid (n := n) source) ≤ _ at paid
  simpa only [unreadLength,found,Option.map_some,Option.getD_some] using paid

end DirectedFlowCutGap.RefutationTreeWire
