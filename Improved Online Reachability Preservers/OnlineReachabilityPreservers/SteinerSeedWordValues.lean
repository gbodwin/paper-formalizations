import OnlineReachabilityPreservers.SteinerEndpointUnaryBatchMachine
import OnlineReachabilityPreservers.SteinerForestScaleDistanceRounds
import OnlineReachabilityPreservers.SteinerSamplingWork
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedStartMachine

/-! Use the native unary row converter on the exact fair-word values. -/

namespace OnlineReachabilityPreservers

open Turing

private theorem seedWordValue_appendBit (word : List Bool) (bit : Bool) :
    binaryWordValue (word++[bit]) = binaryWordValue word+(if bit then 2^word.length else 0) := by
  induction word with
  | nil => cases bit <;> rfl
  | cons head word ih =>
    simp only [List.cons_append,List.length_cons,binaryWordValue,ih,pow_succ]
    cases bit
    · simp
    · simp
      omega

/-- Reading the big-endian fair word in reverse gives the same numerical
value to the low-first native arithmetic, including high zeros. -/
theorem binaryWordValue_reverse_uniformBits {w : ℕ} (word : Fin w → Bool) :
    binaryWordValue (List.ofFn word).reverse = (uniformBitsEquiv w word).val := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.ofFn_succ,List.reverse_cons,seedWordValue_appendBit,List.length_reverse,List.length_ofFn,ih]
    change _ = (uniformBitsEquiv w (fun i => word i.succ)).val+2^w*(finTwoEquiv.symm (word 0)).val
    cases h : word 0 <;> simp [finTwoEquiv]

/-- Present a fair word at the same width with its low bit first. -/
def steinerSeedValueWord {w : ℕ} (value : Fin (2^w)) : List Bool :=
  (List.ofFn ((uniformBitsEquiv w).symm value)).reverse

theorem steinerSeedValueWord_length {w : ℕ} (value : Fin (2^w)) :
    (steinerSeedValueWord value).length = w := by simp [steinerSeedValueWord]

theorem steinerSeedValueWord_value {w : ℕ} (value : Fin (2^w)) :
    binaryWordValue (steinerSeedValueWord value) = value.val := by
  simp only [steinerSeedValueWord,binaryWordValue_reverse_uniformBits,Equiv.apply_symm_apply]

/-- The native converter's input has one framed word per typed seed value. -/
def encodeSteinerSeedValueWords {w : ℕ} (values : List (Fin (2^w))) : List (Option Bool) :=
  encodeSteinerBinaryEndpointWords (values.map steinerSeedValueWord)

theorem encodeSteinerSeedValueWords_length {w : ℕ} (values : List (Fin (2^w))) :
    (encodeSteinerSeedValueWords values).length = (w+1)*values.length := by
  rw [encodeSteinerSeedValueWords,encodeSteinerBinaryEndpointWords_length,List.map_map]
  induction values with
  | nil => simp
  | cons value rest ih =>
    simp only [List.length_map,List.length_cons,List.map_cons,List.sum_cons,Function.comp_def,steinerSeedValueWord_length,
      Nat.mul_succ] at *
    omega

private theorem steinerSeedValueWord_map {w : ℕ} (values : List (Fin (2^w))) :
    (values.map steinerSeedValueWord).map binaryWordValue = values.map Fin.val := by
  simp only [List.map_map,Function.comp_def,steinerSeedValueWord_value]

/-- The same native converter returns the original typed values in order,
as unary rows, with time proportional to the input and unary magnitudes. -/
def steinerSeedValueWordsMachine_run {w : ℕ} (values : List (Fin (2^w))) :
    TM2OutputsInTime steinerEndpointUnaryBatchMachine (encodeSteinerSeedValueWords values)
      (some (encodeSteinerUnaryEndpointValues (values.map Fin.val)))
      (4*((w+1)*values.length)+5*(values.map Fin.val).sum+2) := by
  have run := steinerEndpointUnaryBatchMachine_run (values.map steinerSeedValueWord)
  change TM2OutputsInTime steinerEndpointUnaryBatchMachine (encodeSteinerSeedValueWords values) _
    (4*(encodeSteinerSeedValueWords values).length+5*((values.map steinerSeedValueWord).map binaryWordValue).sum+2) at run
  rw [steinerSeedValueWord_map,encodeSteinerSeedValueWords_length] at run
  exact run

/-- If all values are below a shared cap, the bound uses only their
count, width, and the cap. -/
def steinerSeedValueWordsMachine_bounded {w : ℕ} (values : List (Fin (2^w))) (cap : ℕ)
    (bounded : ∀ value ∈ values, value.val < cap) :
    TM2OutputsInTime steinerEndpointUnaryBatchMachine (encodeSteinerSeedValueWords values)
      (some (encodeSteinerUnaryEndpointValues (values.map Fin.val)))
      (4*((w+1)*values.length)+5*(values.length*cap)+2) := by
  have run := steinerEndpointUnaryBatchMachine_valid (values.map steinerSeedValueWord) (n := cap) (by
    intro word inside
    obtain ⟨value,member,rfl⟩ := List.mem_map.mp inside
    rw [steinerSeedValueWord_value]
    exact bounded _ member)
  change TM2OutputsInTime steinerEndpointUnaryBatchMachine (encodeSteinerSeedValueWords values) _
    (4*(encodeSteinerSeedValueWords values).length+5*((values.map steinerSeedValueWord).length*cap)+2) at run
  rw [steinerSeedValueWord_map,encodeSteinerSeedValueWords_length,List.length_map] at run
  exact run

/-- Polynomial magnitude bound for every early proposal value on an
original graph of the given vertex count, at fixed height. -/
def steinerForestSeedValueBound (n height : ℕ) : ℕ :=
  2*(1+2*n*(n+1)^(height+1))

theorem steinerForestSeedValueBound_lt {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (value : Fin (2^((forestScale G height).log2+1))) :
    value.val < steinerForestSeedValueBound n height := by
  let dist (d : Fin n × Fin n) := hops G d.1 d.2
  have scale : forestScale G height ≤ 1+2*n*(n+1)^(height+1) := by
    rw [← forestScaleFromDistanceRounds_eq G dist (fun _ => rfl) height]
    exact forestScaleFromDistanceRounds_le dist height
  apply value.isLt.trans_le
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.log2_self_le (forestScale_pos G height).ne').trans scale)

/-- Every early word can be converted to a unary value at the checked
fixed-height magnitude bound for that graph. -/
def steinerSeedValueWordsMachine_early {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (values : List (Fin (2^((forestScale G height).log2+1)))) :
    TM2OutputsInTime steinerEndpointUnaryBatchMachine (encodeSteinerSeedValueWords values)
      (some (encodeSteinerUnaryEndpointValues (values.map Fin.val)))
      (4*((forestScale G height).log2+2)*values.length+5*(values.length*steinerForestSeedValueBound n height)+2) := by
  have run := steinerSeedValueWordsMachine_bounded values (steinerForestSeedValueBound n height)
    (fun value _ => steinerForestSeedValueBound_lt G height value)
  simpa only [Nat.mul_assoc] using run

/-- Tags shared by the native decoder's data words and the unary converter. -/
def steinerGraphSeedWordSymbol (symbol : Option Bool) : SteinerGraphSeedStartSymbol :=
  Sum.inr (Sum.inr (Sum.inr symbol))

/-- Delimiter between the early words and the remaining seed fields. -/
def steinerGraphSeedEarlyDivider : SteinerGraphSeedStartSymbol :=
  Sum.inr (Sum.inl false)

/-- The graph decoder emits early sample words with the high bit first. -/
def encodeSteinerGraphSeedEarlyWords {w : ℕ} (values : List (Fin (2^w))) : List SteinerGraphSeedStartSymbol :=
  values.flatMap fun value =>
    (List.ofFn ((uniformBitsEquiv w).symm value)).map (fun bit => steinerGraphSeedWordSymbol (some bit))++
      [steinerGraphSeedWordSymbol none]

theorem encodeSteinerGraphSeedEarlyWords_length {w : ℕ} (values : List (Fin (2^w))) :
    (encodeSteinerGraphSeedEarlyWords values).length = (w+1)*values.length := by
  induction values with
  | nil => simp [encodeSteinerGraphSeedEarlyWords]
  | cons value rest ih =>
    simp only [encodeSteinerGraphSeedEarlyWords,List.flatMap_cons,List.length_append,List.length_map,
      List.length_ofFn,List.length_nil,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

/-- The prepared native output starts with the high-first early rows
and their outer delimiter, independently of the remaining fields. -/
theorem encodeSteinerPreparedSeedFields_earlyPrefix {w n m : ℕ} (fields : SteinerSeedFieldLists w n m) :
    let packet : List SteinerGraphSeedStartSymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
    let early := encodeSteinerGraphSeedEarlyWords fields.1
    packet = early++steinerGraphSeedEarlyDivider::packet.drop (early.length+1) := by
  obtain ⟨early,hubs,arcs,tail⟩ := fields
  dsimp only
  simp only [encodeSteinerPreparedSeedFields,List.map_append,List.map_cons]
  have same : ∀ (rows : List (Fin (2^w))),
      (rows.flatMap (fun value =>
        (List.ofFn ((uniformBitsEquiv w).symm value)).map
          (fun bit : Bool => (Sum.inr (some bit) : SteinerSeedWordsSymbol))++[Sum.inr none])).map
          (fun symbol => (Sum.inr (Sum.inr symbol) : SteinerGraphSeedStartSymbol)) =
        encodeSteinerGraphSeedEarlyWords rows := by
    intro rows
    simp only [encodeSteinerGraphSeedEarlyWords,List.map_flatMap,List.map_append,List.map_map,List.map_singleton,
      Function.comp_def,steinerGraphSeedWordSymbol]
  erw [List.map_map,same]
  simp [steinerGraphSeedEarlyDivider,List.drop_append,List.drop]
  rfl

end OnlineReachabilityPreservers
