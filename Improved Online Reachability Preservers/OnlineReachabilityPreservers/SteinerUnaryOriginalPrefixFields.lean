import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoutedEarlyReplayMachine
import OnlineReachabilityPreservers.SteinerUnaryLateHubLegsMachine

/-! Relate the actual early replay archives to the original late worker inputs. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixArchiveSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixArchiveWord := List PrefixArchiveSymbol
private abbrev PrefixLateSymbol := SteinerGraphSeedStartSymbol

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

/-- Decidable equality on the archive alphabet, for the native boundary and symbol tests. -/
def steinerOriginalPrefixArchiveDecidableEq : DecidableEq PrefixArchiveSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledJobChoiceSymbol)))

private instance : DecidableEq PrefixArchiveSymbol := steinerOriginalPrefixArchiveDecidableEq

/-- The delimiter separating the archived fields of the early replay. -/
def steinerOriginalPrefixArchiveDivider : PrefixArchiveSymbol := Sum.inl ()

/-- Separate the original graph word and the finite tape word without emitting any arrivals. -/
def steinerOriginalPrefixContextFields {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    PrefixArchiveWord × PrefixArchiveWord :=
  let fields := steinerForestOriginalRoutedInputFields graph [] tape
  (fields.1,fields.2.val)

/-- The original context's two input fields do not contain the outer delimiter. -/
theorem steinerOriginalPrefixContextFields_safe {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    let fields := steinerOriginalPrefixContextFields graph tape
    steinerOriginalPrefixArchiveDivider ∉ fields.1 ∧ steinerOriginalPrefixArchiveDivider ∉ fields.2 :=
  let facts := (steinerForestOriginalRoutedInputFields graph [] tape).2.property
  ⟨facts.1,facts.2.1⟩

/-- The kept late queue starts before the original chronological history and remaining quota frame. -/
def steinerOriginalPrefixFrontier {n : ℕ} (arrivals : List (Fin n × Fin n)) : PrefixArchiveWord :=
  let trace := distinctNonselfTrace arrivals
  encodeSteinerForestOriginalNextArrival trace.reverse (steinerEarlyCutoff n-trace.length) []

/-- Locate the early graph trace, the original separate fields, and the late arrivals in the actual machine return. -/
theorem steinerOriginalPrefixEarlyArchives {n : ℕ} (height : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let output := steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape
    let context := steinerOriginalPrefixContextFields graph tape
    let late := (distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n)
    output 0=steinerForestOriginalEarlyTraceWord (steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape) ∧
      output 114=(context.1++steinerOriginalPrefixArchiveDivider::(context.2++[steinerOriginalPrefixArchiveDivider])).reverse ∧
      output 117=(late.flatMap steinerForestOriginalRoundArrivalWord++
        steinerOriginalPrefixArchiveDivider::steinerOriginalPrefixFrontier arrivals).reverse := by
  intro output context late
  let frame := (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).val
  have fields : frame.graph=context.1 ∧ frame.tape=context.2 ∧
      frame.following=late.flatMap steinerForestOriginalRoundArrivalWord++
        steinerOriginalPrefixArchiveDivider::steinerOriginalPrefixFrontier arrivals := by
    dsimp only [frame]
    unfold steinerForestOriginalRoutedEarlyFrame
    generalize archiveEq : steinerForestOriginalRoutedInputFields graph arrivals tape=data
    rcases data with ⟨graphWord,⟨tapeWord,wellFormed⟩⟩
    rcases wellFormed with ⟨graphSafe,tapeSafe,archiveShape,inputShape⟩
    have graphEq := congrArg Sigma.fst archiveEq
    have tapeEq := congrArg (fun d => d.2.val) archiveEq
    exact ⟨graphEq.symm,tapeEq.symm,rfl⟩
  refine ⟨rfl,?_,?_⟩
  · change (frame.graph++steinerOriginalPrefixArchiveDivider::(frame.tape++[steinerOriginalPrefixArchiveDivider])).reverse=_
    rw [fields.1,fields.2.1]
  · change frame.following.reverse=_
    rw [fields.2.2]

/-- Map one archived graph atom to the original graph-and-seed input alphabet. -/
def steinerOriginalPrefixContextGraphAtom : PrefixArchiveSymbol → PrefixLateSymbol
  | .inr (.inl (.inr (.inr atom))) => Sum.inr (Sum.inr atom)
  | _ => Sum.inl ()

private def prefixArchiveEncodedBit (bit : Bool) : PrefixArchiveSymbol :=
  ((steinerOriginalPrefixContextFields (n := 0) [] [bit]).2.head?).getD steinerOriginalPrefixArchiveDivider

/-- Decode a finite-tape bit from the early archive's tape field. -/
def steinerOriginalPrefixContextBit (symbol : PrefixArchiveSymbol) : PrefixLateSymbol :=
  steinerGraphSeedWordSymbol (some (decide (symbol=prefixArchiveEncodedBit true)))

/-- The original graph and finite tape convert to the exact input consumed by the late workers. -/
theorem steinerOriginalPrefixContextFields_raw {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    let fields := steinerOriginalPrefixContextFields graph tape
    fields.1.map steinerOriginalPrefixContextGraphAtom ++ Sum.inr (Sum.inl false)::fields.2.map steinerOriginalPrefixContextBit =
      encodeSteinerUnaryGraphSeedStart graph tape := by
  intro fields
  let graphWire (atom : SteinerUnaryCappedRowsSymbol) : PrefixArchiveSymbol := Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
  have original : fields.1=(encodeSteinerUnaryGraphHopCodes graph).map graphWire := rfl
  have bits : fields.2=tape.map prefixArchiveEncodedBit := rfl
  have oneBit (bit : Bool) : steinerOriginalPrefixContextBit (prefixArchiveEncodedBit bit)=steinerGraphSeedWordSymbol (some bit) := by
    cases bit <;> rfl
  rw [original,bits]
  simp only [List.map_map,Function.comp_def,graphWire,steinerOriginalPrefixContextGraphAtom,oneBit,
    encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.map_append,List.map_cons]
  rfl

private def prefixArchiveRequestTally : PrefixArchiveSymbol :=
  (steinerForestOriginalRoundArrivalWord (n := 2) (1,0)).head?.getD steinerOriginalPrefixArchiveDivider
private def prefixArchiveRequestEnd : PrefixArchiveSymbol :=
  (steinerForestOriginalRoundArrivalWord (n := 1) (0,0)).head?.getD steinerOriginalPrefixArchiveDivider

/-- Decode a unary endpoint tally or boundary in the early replay's request alphabet. -/
def steinerOriginalPrefixRequestAtom (symbol : PrefixArchiveSymbol) : PrefixLateSymbol :=
  steinerGraphSeedWordSymbol (if symbol=prefixArchiveRequestTally then some true else none)

private theorem prefixArchiveRequestAtoms {n : ℕ} (request : Fin n × Fin n) :
    (steinerForestOriginalRoundArrivalWord request).map steinerOriginalPrefixRequestAtom=
      encodeSteinerUnaryCutRowStream [request] := by
  rw [← steinerUnaryOriginalLateDemand_bare]
  let tally := steinerGraphSeedWordSymbol (some true)
  let endOfField := steinerGraphSeedWordSymbol none
  change ((List.replicate request.1.val prefixArchiveRequestTally++[prefixArchiveRequestEnd])++
    (List.replicate request.2.val prefixArchiveRequestTally++[prefixArchiveRequestEnd])).map steinerOriginalPrefixRequestAtom=
    (List.replicate request.1.val tally++[endOfField])++(List.replicate request.2.val tally++[endOfField])
  simp only [List.map_append,List.map_replicate,List.map_singleton,
    show steinerOriginalPrefixRequestAtom prefixArchiveRequestTally=tally from rfl,
    show steinerOriginalPrefixRequestAtom prefixArchiveRequestEnd=endOfField from rfl]

/-- The late request bytes give exactly the chronological directed row list. -/
theorem steinerOriginalPrefixRequests_word {n : ℕ} (requests : List (Fin n × Fin n)) :
    (requests.flatMap steinerForestOriginalRoundArrivalWord).map steinerOriginalPrefixRequestAtom=
      encodeSteinerUnaryCutRowStream requests := by
  induction requests with
  | nil => rfl
  | cons first rest ih =>
    have split := encodeSteinerUnaryArcRows_append ([first].map steinerUnaryArcValues) (rest.map steinerUnaryArcValues)
    rw [← List.map_append] at split
    rw [List.flatMap_cons,List.map_append,prefixArchiveRequestAtoms,ih]
    unfold encodeSteinerUnaryCutRowStream
    change _=(encodeSteinerUnaryArcRows (List.map steinerUnaryArcValues ([first]++rest))).map steinerGraphSeedWordSymbol
    rw [split,List.map_append]

/-- The late queue has one outer delimiter after its complete terminal records. -/
theorem steinerOriginalPrefixRequests_safe {n : ℕ} (requests : List (Fin n × Fin n)) :
    steinerOriginalPrefixArchiveDivider ∉ requests.flatMap steinerForestOriginalRoundArrivalWord := by
  intro present
  obtain ⟨request,_,inside⟩ := List.mem_flatMap.mp present
  exact steinerForestOriginalRoundArrivalWord_safe request inside

end OnlineReachabilityPreservers
