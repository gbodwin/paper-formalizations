import OnlineReachabilityPreservers.SteinerUnaryThinProbeArrivalMachine

/-! Expose the sparse native input frame used by the arrival loop. -/

namespace OnlineReachabilityPreservers

private abbrev ThinInputSymbol := SteinerThinAdmissionSymbol
private abbrev ThinInputWord := List ThinInputSymbol
private abbrev ThinInputGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinInputRows := List SteinerForestScheduledLegEndpointSymbol

/-- The two active query tapes start empty. The raw graph, cutoff bits and
count are separate from the arriving row and the saved admitted history. -/
def steinerUnaryThinProbeInputTapes (graph : ThinInputGraph) (bits : List Bool) (n : ℕ)
    (carry : ThinInputGraph) (candidate history suffix : ThinInputRows) (port : Fin 82) : ThinInputWord :=
  match port.val with
  | 48 => carry.map Sum.inl
  | 54 => suffix.map Sum.inr
  | 62 => graph.map Sum.inl
  | 68 => bits.map (fun bit => Sum.inl (steinerGraphSeedWordSymbol (some bit)))
  | 71 => (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl
  | 72 => candidate.map Sum.inr
  | 73 => history.map Sum.inr
  | _ => []

/-- The sparse chart is exactly the typed start of the verified probe and
admission program. -/
theorem steinerUnaryThinProbeArrivalStart_tapes (graph : ThinInputGraph) (bits : List Bool) (n : ℕ)
    (carry : ThinInputGraph) (candidate history suffix : ThinInputRows) :
    (steinerUnaryThinProbeArrivalStart graph bits n carry candidate history suffix).stk =
      steinerUnaryThinProbeInputTapes graph bits n carry candidate history suffix := by
  let fields : Fin 4 → ThinInputGraph := ![graph,[],[],[]]
  let frame := steinerUnaryThinClassifierBinaryFrameStart fields bits n carry
  let admission := steinerUnaryThinAdmissionStart (frame.stk 6) []
  let binary := steinerUnaryThinBinaryAdmissionStart fields bits n carry []
  let framedHistory := steinerUnaryThinHistoryFrameStart candidate history suffix
  let combined := steinerUnaryThinBinaryHistoryAdmissionStart fields bits n carry candidate history suffix
  let low (port : Fin 62) : ThinInputWord := if port=48 then carry.map Sum.inl else []
  let high (port : Fin 10) : ThinInputWord :=
    (frame.stk (if port.val<6 then Fin.castAdd 1 port else port.succ)).map Sum.inl
  let archive (port : Fin 4) : ThinInputWord := (framedHistory.stk (Fin.castAdd 1 port)).map Sum.inr
  let adj := (framedHistory.stk 4).map (Sum.inr : SteinerForestScheduledLegEndpointSymbol → ThinInputSymbol)
  have lower : admission.stk = low := by
    funext port
    fin_cases port <;> rfl
  have partition : binary.stk = Fin.addCases (motive := fun _ => ThinInputWord) low high := by
    change Fin.addCases (motive := fun _ => ThinInputWord) admission.stk high = _
    rw [lower]
  have upper : high = ![graph.map Sum.inl,[],[],[],[],[],
      bits.map (fun bit => Sum.inl (steinerGraphSeedWordSymbol (some bit))),[],[],
      (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl] := by
    funext port
    fin_cases port <;> try rfl
    change (bits.map (fun bit => steinerGraphSeedWordSymbol (some bit))).map Sum.inl = _
    rw [List.map_map]
    rfl
  have saved : archive = ![candidate.map Sum.inr,history.map Sum.inr,[],[]] := by
    funext port
    fin_cases port <;> rfl
  have memory : combined.stk =
      Fin.addCases (motive := fun _ => ThinInputWord) (Function.update binary.stk 54 adj) archive := rfl
  have tail : adj = suffix.map Sum.inr := rfl
  change Fin.addCases (m := 80) (n := 2) (motive := fun _ => ThinInputWord)
    (Fin.addCases (m := 78) (n := 2) (motive := fun _ => ThinInputWord)
      (Fin.addCases (m := 76) (n := 2) (motive := fun _ => ThinInputWord) combined.stk (fun _ => []))
      (fun _ => [])) (fun _ => []) = _
  rw [memory,partition,upper,saved,tail]
  funext port
  refine Fin.addCases (m := 80) (n := 2) ?_ ?_ port
  · intro p
    simp only [Fin.addCases_left]
    refine Fin.addCases (m := 78) (n := 2) ?_ ?_ p
    · intro q
      simp only [Fin.addCases_left]
      refine Fin.addCases (m := 76) (n := 2) ?_ ?_ q
      · intro r
        simp only [Fin.addCases_left]
        refine Fin.addCases (m := 72) (n := 4) ?_ ?_ r
        · intro s
          simp only [Fin.addCases_left]
          refine Fin.addCases (m := 62) (n := 10) ?_ ?_ s
          · intro i
            by_cases suffixPort : i = 54
            · subst i
              rfl
            have off : Fin.castAdd 10 i ≠ (54 : Fin 72) := by
              intro eq
              exact suffixPort (Fin.ext (congrArg (@Fin.val 72) eq))
            rw [Function.update_of_ne off,Fin.addCases_left]
            by_cases carryPort : i=48
            · subst i
              rfl
            simp only [low,carryPort,ite_false,steinerUnaryThinProbeInputTapes,Fin.val_castAdd]
            have noCarry : i.val≠48 := fun eq => carryPort (Fin.ext eq)
            have noSuffix : i.val≠54 := fun eq => suffixPort (Fin.ext eq)
            have have62 : i.val≠62 := by omega
            have have68 : i.val≠68 := by omega
            have have71 : i.val≠71 := by omega
            have have72 : i.val≠72 := by omega
            have have73 : i.val≠73 := by omega
            split <;> simp_all
          · intro i
            fin_cases i <;> rfl
        · intro i
          fin_cases i <;> rfl
      · intro i
        fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

end OnlineReachabilityPreservers
