import DirectedFlowCutGap.MeasuredFactorRefutation
import DirectedFlowCutGap.EncodedVertexInput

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

end DirectedFlowCutGap.RefutationTreeWire
