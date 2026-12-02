import OnlineReachabilityPreservers.SteinerUnaryThinProbeInputTapes
import OnlineReachabilityPreservers.SteinerUnaryThinReloadFrameMachine

/-! Match the loaded work tapes directly to the native reveal's input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinArchivedSymbol := SteinerThinAdmissionSymbol
private abbrev ThinArchivedWord := List ThinArchivedSymbol
private abbrev ThinArchivedGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinArchivedQueue := List SteinerForestScheduledLegEndpointSymbol

/-- Keep the graph, raw cutoff and unary count on their separate archive tapes. -/
def steinerUnaryThinArchiveWords (graph : ThinArchivedGraph) (bits : List Bool) (n : ℕ) :
    Fin 5 → ThinArchivedWord :=
  ![graph.map Sum.inl,
    bits.map (fun bit => Sum.inl (steinerGraphSeedWordSymbol (some bit))),
    (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl,[],[]]

/-- Only the next arrival and the carried history occupy the worker's part of
the frame before loading the cached fields. -/
def steinerUnaryThinArchivedInputTapes (graph : ThinArchivedGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinArchivedQueue) : Fin 87 → ThinArchivedWord :=
  Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinArchivedWord)
    (steinerUnaryThinProbeInputTapes [] [] 0 [] candidate history [])
    (steinerUnaryThinArchiveWords graph bits n)

/-- The copied fields complete the exact work frame while retaining the archive. -/
theorem steinerUnaryThinArchivedInputTapes_loaded (graph : ThinArchivedGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinArchivedQueue) :
    steinerUnaryThinReloadFrameTapes (steinerUnaryThinArchivedInputTapes graph bits n candidate history) =
      Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinArchivedWord)
        (steinerUnaryThinProbeArrivalStart graph bits n [] candidate history []).stk
        (steinerUnaryThinArchiveWords graph bits n) := by
  rw [steinerUnaryThinProbeArrivalStart_tapes]
  funext port
  refine Fin.addCases (m := 82) (n := 5) ?_ ?_ port
  · intro i
    by_cases graphPort : i=62
    · subst i
      let word : ThinArchivedWord := graph.map Sum.inl
      change word++[] = word
      exact List.append_nil _
    by_cases bitsPort : i=68
    · subst i
      let word : ThinArchivedWord := bits.map (fun bit => Sum.inl (steinerGraphSeedWordSymbol (some bit)))
      change word++[] = word
      exact List.append_nil _
    by_cases capPort : i=71
    · subst i
      let word : ThinArchivedWord := (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl
      change word++[] = word
      exact List.append_nil _
    have otherGraph : Fin.castAdd 5 i ≠ (62 : Fin 87) :=
      fun eq => graphPort (Fin.ext (congrArg (@Fin.val 87) eq))
    have otherBits : Fin.castAdd 5 i ≠ (68 : Fin 87) :=
      fun eq => bitsPort (Fin.ext (congrArg (@Fin.val 87) eq))
    have otherCount : Fin.castAdd 5 i ≠ (71 : Fin 87) :=
      fun eq => capPort (Fin.ext (congrArg (@Fin.val 87) eq))
    simp only [steinerUnaryThinReloadFrameTapes,Function.update_of_ne otherGraph,Function.update_of_ne otherBits,
      Function.update_of_ne otherCount,steinerUnaryThinArchivedInputTapes,Fin.addCases_left,steinerUnaryThinProbeInputTapes]
    have notGraph : i.val≠62 := fun eq => graphPort (Fin.ext eq)
    have notBits : i.val≠68 := fun eq => bitsPort (Fin.ext eq)
    have notCount : i.val≠71 := fun eq => capPort (Fin.ext eq)
    split <;> simp_all
  · intro i
    fin_cases i <;> rfl

/-- The actual loader reaches the typed reveal input with its original
archive still present. Only the three archived word lengths enter its clock. -/
noncomputable def steinerUnaryThinReloadFrame_toProbe (graph : ThinArchivedGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinArchivedQueue) :
    let archived := steinerUnaryThinArchivedInputTapes graph bits n candidate history
    let worker := steinerUnaryThinProbeArrivalStart graph bits n [] candidate history []
    EvalsToInTime steinerUnaryThinReloadFrameMachine.step (steinerUnaryThinReloadFrameStart archived)
      (some ⟨none,steinerUnaryThinReloadFrameMachine.initialState,
        Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinArchivedWord)
          worker.stk (steinerUnaryThinArchiveWords graph bits n)⟩)
      (3*(graph.length+bits.length+n)+10) := by
  intro archived worker
  have loaded := steinerUnaryThinReloadFrameMachine_run archived rfl rfl
  have ready : steinerUnaryThinReloadFrameHalted archived =
      ⟨none,steinerUnaryThinReloadFrameMachine.initialState,
        Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinArchivedWord)
          worker.stk (steinerUnaryThinArchiveWords graph bits n)⟩ := by
    change (⟨none,steinerUnaryThinReloadFrameMachine.initialState,steinerUnaryThinReloadFrameTapes archived⟩ :
      steinerUnaryThinReloadFrameMachine.Cfg)=_
    rw [steinerUnaryThinArchivedInputTapes_loaded]
  rw [ready] at loaded
  have graphLength : (archived 82).length = graph.length := List.length_map ..
  have bitLength : (archived 83).length = bits.length := List.length_map ..
  have tallyLength : (archived 84).length = n := (List.length_map ..).trans List.length_replicate
  simpa only [graphLength,bitLength,tallyLength] using loaded

end OnlineReachabilityPreservers
