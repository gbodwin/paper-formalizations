import OnlineReachabilityPreservers.SteinerUnaryThinTraceMachine

/-! The native thin trace's two demand fragments use the same ordered set of live fields. -/

namespace OnlineReachabilityPreservers

private abbrev ThinTraceFieldWord := List SteinerGraphSeedStartSymbol
private def traceFieldMark : SteinerGraphSeedStartSymbol := Sum.inl ()
private def traceFieldEnd : SteinerGraphSeedStartSymbol := steinerGraphSeedWordSymbol none
private def traceFieldFalse : SteinerGraphSeedStartSymbol := steinerGraphSeedWordSymbol (some false)
private def traceFieldDivider : SteinerGraphSeedStartSymbol := Sum.inr (Sum.inr (Sum.inl true))
private def traceFieldPrepared : SteinerGraphSeedStartSymbol := Sum.inr (Sum.inl true)
private def traceFieldSeedDivider : SteinerGraphSeedStartSymbol := steinerGraphSeedEarlyDivider
private def traceFieldCount (count : ℕ) : ThinTraceFieldWord :=
  List.replicate count (steinerGraphSeedWordSymbol (some true))
private def traceFieldKey (count : ℕ) : ThinTraceFieldWord := traceFieldCount count++[traceFieldEnd]
private def traceFieldBits (bits : List Bool) : ThinTraceFieldWord := bits.map (steinerGraphSeedWordSymbol ∘ some)

/-- The two endpoints change on each arrival. The remaining words come from the cached graph and seed. -/
inductive SteinerThinTraceField where
  | source | target | dimension | supply | arcs | tableKeys | ceiling | factor | samples
  deriving DecidableEq

instance : Fintype SteinerThinTraceField where
  elems := {.source,.target,.dimension,.supply,.arcs,.tableKeys,.ceiling,.factor,.samples}
  complete field := by cases field <;> decide

/-- A packet consists of literal markers and whole words from the live tape fields. -/
abbrev SteinerThinTracePart := SteinerGraphSeedStartSymbol ⊕ SteinerThinTraceField

/-- The rounded-query header and the fractional request share the first fragment. -/
def steinerThinTracePrefixLayout : List SteinerThinTracePart :=
  [.inr .target,.inr .source,.inr .dimension,.inl traceFieldEnd,.inl traceFieldMark,
   .inr .samples,.inl traceFieldPrepared,.inr .dimension,.inl traceFieldFalse,.inr .factor,.inl traceFieldMark,
   .inl traceFieldSeedDivider,.inr .supply,.inl traceFieldEnd,.inr .dimension,.inl traceFieldFalse,.inr .source,
   .inl traceFieldDivider,.inl traceFieldMark,.inr .supply,.inl traceFieldEnd,.inr .target,.inl traceFieldSeedDivider,
   .inr .dimension,.inl traceFieldEnd,.inr .tableKeys,.inl traceFieldMark,.inl traceFieldDivider,
   .inl traceFieldMark,.inr .dimension,.inl traceFieldFalse,.inl traceFieldPrepared]

/-- The second fragment contains the ceiling and the directed original-graph interval query. -/
def steinerThinTraceSuffixLayout : List SteinerThinTracePart :=
  [.inl traceFieldPrepared,.inl traceFieldMark,.inr .ceiling,.inl traceFieldDivider,.inr .source,.inr .target,
   .inr .arcs,.inl traceFieldMark,.inr .dimension,.inl traceFieldEnd,.inr .arcs]

/-- The concrete words held for an arrival and for its shared original graph and samples. -/
def steinerThinTraceFieldWords {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    SteinerThinTraceField → ThinTraceFieldWord
  | .source => traceFieldKey demand.1.val
  | .target => traceFieldKey demand.2.val
  | .dimension => traceFieldCount n
  | .supply => traceFieldCount supply
  | .arcs => encodeSteinerUnaryCutRowStream arcs
  | .tableKeys => encodeSteinerUnaryCutRowStream keys
  | .ceiling => traceFieldBits ceiling
  | .factor => traceFieldBits factor
  | .samples => encodeSteinerUnaryThinRoundingSampleStream samples

/-- Reading the layout in order emits the original symbols of each word. -/
def assembleSteinerThinTraceFragment (fields : SteinerThinTraceField → ThinTraceFieldWord) :
    List SteinerThinTracePart → ThinTraceFieldWord :=
  List.flatMap (Sum.elim (fun symbol => [symbol]) fields)

private theorem traceFieldGraphShape {n : ℕ} (arcs : List (Fin n × Fin n)) :
    (encodeSteinerUnaryGraphHopCodes arcs).map (Sum.inr ∘ Sum.inr) =
      traceFieldKey n++encodeSteinerUnaryCutRowStream arcs := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    encodeSteinerUnaryCutRowStream,traceFieldKey,traceFieldCount,traceFieldEnd,List.map_append,List.map_cons,
    List.map_replicate,List.map_map,List.append_assoc,List.singleton_append,Function.comp_def]
  rfl

private theorem traceFieldShortestPrefix {n : ℕ} (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath [] source target =
      traceFieldKey target.val++(traceFieldKey source.val++traceFieldKey n) := by
  change (encodeSteinerUnaryGraphHopLookup [] source target).map (Sum.inr ∘ Sum.inr)=_
  rw [encodeSteinerUnaryGraphHopLookup,List.map_append,traceFieldGraphShape]
  simp only [encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.map_replicate,List.map_cons,traceFieldKey,traceFieldCount,traceFieldEnd,List.append_assoc,List.cons_append,
    show encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n))=[] from rfl]
  rfl

private theorem traceFieldRoundedPrefix {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (demand : Fin n × Fin n) :
    encodeSteinerUnaryThinRoundedService samples factor [] demand.1 demand.2 =
      traceFieldKey demand.2.val++(traceFieldKey demand.1.val++(traceFieldKey n++traceFieldMark::
        (encodeSteinerUnaryThinRoundingSampleStream samples++traceFieldPrepared::
          (traceFieldCount n++traceFieldFalse::(traceFieldBits factor++[traceFieldMark]))))) := by
  change (encodeSteinerUnaryGraphShortestPath [] demand.1 demand.2 ++ traceFieldMark ::
    (encodeSteinerUnaryThinRoundingSampleStream samples ++ traceFieldPrepared ::
      ((traceFieldCount n ++ [traceFieldFalse]) ++ (traceFieldBits factor ++ [traceFieldMark])))) = _
  rw [traceFieldShortestPrefix]
  simp only [List.append_assoc,List.singleton_append]

private theorem traceFieldIntervalShape {n : ℕ} (arcs : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    encodeSteinerUnaryIntervalRows arcs demand =
      traceFieldKey demand.1.val++(traceFieldKey demand.2.val++
        (encodeSteinerUnaryCutRowStream arcs++traceFieldMark::(traceFieldKey n++encodeSteinerUnaryCutRowStream arcs))) := by
  change traceFieldKey demand.1.val++(traceFieldKey demand.2.val++
    (encodeSteinerUnaryCutRowStream arcs++traceFieldMark::(encodeSteinerUnaryGraphHopCodes arcs).map (Sum.inr ∘ Sum.inr))) = _
  rw [traceFieldGraphShape]

/-- The two layouts reconstruct the exact verified demand worker's fragments. -/
theorem steinerThinTraceLayouts_eq {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let words := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    (assembleSteinerThinTraceFragment words steinerThinTracePrefixLayout,
      assembleSteinerThinTraceFragment words steinerThinTraceSuffixLayout) =
      encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply := by
  intro words
  apply Prod.ext
  · let dimension := traceFieldCount n++[traceFieldFalse]
    let middle := traceFieldMark::(traceFieldKey supply++(traceFieldKey demand.2.val++traceFieldSeedDivider::
      (traceFieldKey n++(encodeSteinerUnaryCutRowStream keys++[traceFieldMark]))))
    change assembleSteinerThinTraceFragment words steinerThinTracePrefixLayout =
      encodeSteinerUnaryThinRoundedService samples factor [] demand.1 demand.2 ++ traceFieldSeedDivider ::
        (traceFieldKey supply++((dimension++traceFieldKey demand.1.val)++traceFieldDivider::
          (middle++traceFieldDivider::(traceFieldMark::(dimension++[traceFieldPrepared])))))
    rw [traceFieldRoundedPrefix]
    simp only [assembleSteinerThinTraceFragment,steinerThinTracePrefixLayout,words,steinerThinTraceFieldWords,dimension,middle,
      traceFieldKey,List.flatMap_cons,List.flatMap_nil,Sum.elim_inl,Sum.elim_inr,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil]
  · change assembleSteinerThinTraceFragment words steinerThinTraceSuffixLayout =
      traceFieldPrepared::traceFieldMark::(traceFieldBits ceiling++traceFieldDivider::encodeSteinerUnaryIntervalRows arcs demand)
    rw [traceFieldIntervalShape]
    simp only [assembleSteinerThinTraceFragment,steinerThinTraceSuffixLayout,words,steinerThinTraceFieldWords,
      traceFieldKey,List.flatMap_cons,List.flatMap_nil,Sum.elim_inl,Sum.elim_inr,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil]

/-- Frame all chronological arrivals after the one initial table in the native trace input. -/
theorem steinerThinTraceLayouts_trace {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) :
    encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples demands supply =
      ((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol).map Sum.inr ++ Sum.inl () ::
        demands.flatMap fun d =>
          let words := steinerThinTraceFieldWords arcs keys ceiling factor samples d supply
          (assembleSteinerThinTraceFragment words steinerThinTracePrefixLayout).map Sum.inr ++ Sum.inl () ::
            ((assembleSteinerThinTraceFragment words steinerThinTraceSuffixLayout).map Sum.inr ++ [Sum.inl ()]) := by
  change _ ++ Sum.inl () :: (demands.flatMap fun d =>
    let pair := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples d supply
    pair.1.map Sum.inr ++ Sum.inl () :: (pair.2.map Sum.inr ++ [Sum.inl ()])) = _
  simp only [← steinerThinTraceLayouts_eq]
  rfl

end OnlineReachabilityPreservers
