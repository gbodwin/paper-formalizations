import OnlineReachabilityPreservers.SteinerUnaryOriginalLateDecisionMachine
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine

/-! Read one live late decision to form its two directed hub requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubLegArc (n : ℕ) := Fin n × Fin n
private abbrev HubLegSymbol := SteinerGraphSeedStartSymbol
private abbrev HubLegWord := List HubLegSymbol
private def hubLegTally : HubLegSymbol := steinerGraphSeedWordSymbol (some true)
private def hubLegEnd : HubLegSymbol := steinerGraphSeedWordSymbol none
private def hubLegBoundary : HubLegSymbol := .inl ()
private def hubLegTag : HubLegSymbol := .inr (.inr (.inl true))
private abbrev hubLegTallies (rank : ℕ) : HubLegWord := List.replicate rank hubLegTally
private def hubLegField (rank : ℕ) : HubLegWord := hubLegTallies rank++[hubLegEnd]

/-- On a hub hit, emit the original source-to-hub and hub-to-target requests in separate lists. -/
def steinerUnaryLateHubLegRows {n : ℕ} (demand : HubLegArc n) (route : Option (SteinerLateIntervalRoute n)) :
    List (HubLegArc n) × List (HubLegArc n) :=
  match route with
  | some (.hub vertex) => ([(demand.1,vertex)],[(vertex,demand.2)])
  | _ => ([],[])

/-- These are the ordered legs of the source `hitRequests` filter on one request. -/
theorem steinerUnaryLateHubLegRows_hit {n : ℕ} (G : Arcs (Fin n)) (S : Finset (Fin n))
    (demand : HubLegArc n) (threshold : ℕ) :
    steinerUnaryLateHubLegRows demand (some (steinerLateIntervalRoute threshold (reachInterval G demand).card (hitHub G S demand))) =
      ((hitRequests G S [demand]).map Prod.fst,(hitRequests G S [demand]).map Prod.snd) := by
  cases found : hitHub G S demand with
  | none =>
    unfold steinerLateIntervalRoute
    simp only [hitRequests,List.filterMap_cons,List.filterMap_nil,found,Option.map_none,List.map_nil]
    split <;> rfl
  | some vertex =>
    simp [steinerUnaryLateHubLegRows,steinerLateIntervalRoute,hitRequests,found]

private instance : DecidableEq HubLegSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype HubLegSymbol := (steinerUnaryOriginalLateDecisionMachine 0).Γk₀Fin

private inductive HubLegStage where
  | inspect | copy (route : Bool) | restore (route : Bool)
  | separate | ends | digits | source | finish
  deriving Fintype

private abbrev HubLegRegister := Option HubLegSymbol
private abbrev HubLegCode := StackMachineTag.Program (Fin 7) HubLegSymbol HubLegStage HubLegRegister

private def hubLegCopy (route : Bool) : StackWordCopy (Fin 7) HubLegSymbol HubLegStage HubLegRegister where
  source := if route then 0 else 1
  scratch := 6
  destination := if route then 4 else 3
  source_scratch := by cases route <;> decide
  source_destination := by cases route <;> decide
  scratch_destination := by cases route <;> decide
  scan := .copy route
  restore := .restore route
  after := some (if route then .ends else .separate)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def hubLegMove (source : Bool) : StackPrefixMove (Fin 7) HubLegSymbol HubLegStage HubLegRegister where
  source := if source then 5 else 3
  destination := if source then 2 else 5
  apart := by cases source <;> decide
  delimiter := if source then none else some hubLegEnd
  insert := []
  again := if source then .source else .separate
  after := some (if source then .finish else .copy true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def hubLegNext (label : HubLegStage) : HubLegCode := load (fun _ => none) (goto fun _ => label)

private def hubLegProgram : HubLegStage → HubLegCode
  | .inspect => peek 0 (fun _ seen => seen) <|
      branch (fun seen => decide (seen=some hubLegTag)) (hubLegNext (.copy false)) (load (fun _ => none) halt)
  | .copy route => (hubLegCopy route).scanCode
  | .restore route => (hubLegCopy route).restorePart.code
  | .separate => (hubLegMove false).code
  | .ends => pop 4 (fun register _ => register) (pop 4 (fun register _ => register)
      (push 2 (fun _ => hubLegEnd) (push 3 (fun _ => hubLegEnd) (hubLegNext .digits))))
  | .digits => pop 4 (fun _ seen => seen) <|
      branch (fun seen => decide (seen=some hubLegTally))
        (push 2 (fun _ => hubLegTally) (push 3 (fun _ => hubLegTally) (hubLegNext .digits)))
        (push 2 (fun _ => hubLegEnd) (hubLegNext .source))
  | .source => (hubLegMove true).code
  | .finish => halt

/-- Produce the exact two original request rows using the route's returned hub code. -/
abbrev steinerUnaryLateHubLegsMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 2
  Γ _ := HubLegSymbol
  Λ := HubLegStage
  σ := HubLegRegister
  main := .inspect
  initialState := none
  m := hubLegProgram

private abbrev HubLegHost := steinerUnaryLateHubLegsMachine
private abbrev HubLegTapes := Fin 7 → HubLegWord
private def hubLegCfg (label : Option HubLegStage) (tapes : HubLegTapes) : HubLegHost.Cfg :=
  ⟨label,none,tapes⟩
private abbrev HubLegRun (first last : HubLegHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubLegHost.step first (some last) ticks
private def hubLegTapes (route demand left right reversed source : HubLegWord) : HubLegTapes :=
  ![route,demand,left,right,reversed,source,[]]

/-- Read the late reply and the untouched reversed demand archive from the decision worker. -/
def steinerUnaryLateHubLegsStart (route demand : HubLegWord) : HubLegHost.Cfg :=
  hubLegCfg (some .inspect) (hubLegTapes route demand [] [] [] [])

/-- Preserve the inputs and return both bare directed request words. -/
def steinerUnaryLateHubLegsHalted (route demand left right : HubLegWord) : HubLegHost.Cfg :=
  hubLegCfg none (hubLegTapes route demand left right [] [])

private def hubLegOne {first last : HubLegHost.Cfg} (step : HubLegHost.step first=some last) :
    HubLegRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def hubLegThen {first middle last : HubLegHost.Cfg} {x y : ℕ}
    (begin : HubLegRun first middle x) (after : HubLegRun middle last y) : HubLegRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ begin after

private def hubLegCopyRun (route : Bool) (reply demand right source : HubLegWord) :
    let word := if route then reply else demand
    let movedRight := if route then right else word.reverse++right
    let movedReply := if route then word.reverse else []
    HubLegRun (hubLegCfg (some (.copy route)) (hubLegTapes reply demand [] right [] source))
      (hubLegCfg (hubLegCopy route).after (hubLegTapes reply demand [] movedRight movedReply source)) (2*word.length+2) := by
  intro word movedRight movedReply
  let tapes := hubLegTapes reply demand [] right [] source
  let part := hubLegCopy route
  have owns : tapes part.source=word := by cases route <;> rfl
  have copy := part.run (host := hubLegProgram) rfl rfl word tapes owns rfl
  have result : Function.update tapes part.destination (word.reverse++tapes part.destination)=
      hubLegTapes reply demand [] movedRight movedReply source := by
    funext p
    cases route <;> fin_cases p <;> first | rfl | exact List.append_nil _
  change HubLegRun (hubLegCfg (some (.copy route)) tapes)
    ⟨part.after,none,Function.update tapes part.destination (word.reverse++tapes part.destination)⟩ (2*word.length+2) at copy
  rw [result] at copy
  exact copy

private def hubLegSeparate (reply demand : HubLegWord) (source : ℕ) (target : HubLegWord) :
    HubLegRun (hubLegCfg (some .separate) (hubLegTapes reply demand [] (hubLegTallies source++hubLegEnd::target) [] []))
      (hubLegCfg (some (.copy true)) (hubLegTapes reply demand [] target [] (hubLegTallies source))) (source+1) := by
  let tapes := hubLegTapes reply demand [] (hubLegTallies source++hubLegEnd::target) [] []
  have split := (hubLegMove false).runUnary (host := hubLegProgram) rfl hubLegTally source (hubLegEnd::target) tapes rfl rfl rfl
  have moved : Function.update (Function.update tapes 5 (hubLegTallies source).reverse) 3 target=
      hubLegTapes reply demand [] target [] (hubLegTallies source) := by
    rw [List.reverse_replicate]
    funext p
    fin_cases p <;> rfl
  change HubLegRun (hubLegCfg (some .separate) tapes)
    ⟨some (.copy true),none,Function.update (Function.update tapes 5 ([]++(hubLegTallies source).reverse++[])) 3 target⟩ (source+1) at split
  simp only [List.nil_append,List.append_nil,moved] at split
  exact split

private def hubLegEnds (reply demand target remaining source : HubLegWord) :
    HubLegRun (hubLegCfg (some .ends) (hubLegTapes reply demand [] target (hubLegBoundary::hubLegEnd::remaining) source))
      (hubLegCfg (some .digits) (hubLegTapes reply demand [hubLegEnd] (hubLegEnd::target) remaining source)) 1 := by
  apply hubLegOne
  apply congrArg (fun t => some (hubLegCfg (some .digits) t))
  funext p
  fin_cases p <;> rfl

private def hubLegDigits (reply demand : HubLegWord) (count : ℕ) (source left right : HubLegWord) :
    HubLegRun (hubLegCfg (some .digits) (hubLegTapes reply demand left right (hubLegTallies count++[hubLegTag]) source))
      (hubLegCfg (some .source) (hubLegTapes reply demand (hubLegEnd::(hubLegTallies count++left)) (hubLegTallies count++right) [] source))
      (count+1) := by
  induction count generalizing left right with
  | zero =>
    apply hubLegOne
    apply congrArg (fun t => some (hubLegCfg (some .source) t))
    funext p
    fin_cases p <;> rfl
  | succ count ih =>
    have one : HubLegRun
        (hubLegCfg (some .digits) (hubLegTapes reply demand left right (hubLegTallies (count+1)++[hubLegTag]) source))
        (hubLegCfg (some .digits) (hubLegTapes reply demand (hubLegTally::left) (hubLegTally::right) (hubLegTallies count++[hubLegTag]) source)) 1 := by
      apply hubLegOne
      have head : hubLegTallies (count+1)=hubLegTally::hubLegTallies count := List.replicate_succ
      rw [head]
      apply congrArg (fun t => some (hubLegCfg (some .digits) t))
      funext p
      fin_cases p <;> rfl
    have both := hubLegThen one (ih (hubLegTally::left) (hubLegTally::right))
    simpa only [show 1+(count+1)=count+1+1 from by omega,hubLegTallies,List.replicate_succ',List.append_assoc,List.singleton_append] using both

private def hubLegDeliver (reply demand left right source : HubLegWord) :
    HubLegRun (hubLegCfg (some .source) (hubLegTapes reply demand left right [] source))
      (steinerUnaryLateHubLegsHalted reply demand (source.reverse++left) right) (source.length+2) := by
  let tapes := hubLegTapes reply demand left right [] source
  have emit := (hubLegMove true).runAll (host := hubLegProgram) rfl source tapes rfl rfl
  have moved : Function.update (Function.update tapes 2 (source.reverse++left)) 5 []=
      hubLegTapes reply demand (source.reverse++left) right [] [] := by
    funext p
    fin_cases p <;> rfl
  change HubLegRun (hubLegCfg (some .source) tapes)
    ⟨some .finish,none,Function.update (Function.update tapes 2 ([]++source.reverse++left)) 5 []⟩ (source.length+1) at emit
  simp only [List.nil_append,moved] at emit
  have halt : HubLegRun (hubLegCfg (some .finish) (hubLegTapes reply demand (source.reverse++left) right [] []))
      (steinerUnaryLateHubLegsHalted reply demand (source.reverse++left) right) 1 := hubLegOne rfl
  have both := hubLegThen emit halt
  exact ⟨both.toEvalsTo,both.steps_le_m.trans (by omega)⟩

private def hubLegNoHit (reply demand : HubLegWord) (different : reply.head?≠some hubLegTag) :
    HubLegRun (steinerUnaryLateHubLegsStart reply demand) (steinerUnaryLateHubLegsHalted reply demand [] []) 1 := by
  apply hubLegOne
  change some (cond (decide (reply.head?=some hubLegTag))
    (hubLegCfg (some (.copy false)) (hubLegTapes reply demand [] [] [] [])) (steinerUnaryLateHubLegsHalted reply demand [] []))=_
  simp [different]

private theorem hubLegEncode {n : ℕ} (d : HubLegArc n) :
    encodeSteinerUnaryCutRowStream [d]=hubLegField d.1.val++hubLegField d.2.val := by
  unfold encodeSteinerUnaryCutRowStream
  rw [List.map_cons,show steinerUnaryArcValues d=(d.1.val,d.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
  simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    hubLegField,hubLegTallies,hubLegEnd,hubLegTally,List.append_assoc,List.singleton_append]
  rfl

/-- The original demand word is one bare row in the graph-query encoding. -/
theorem steinerUnaryOriginalLateDemand_bare {n : ℕ} (d : HubLegArc n) :
    steinerUnaryOriginalLateDemand d=encodeSteinerUnaryCutRowStream [d] := by
  rw [hubLegEncode]
  rfl

/-- Read one decision and demand, preserving both inputs, in linear time. -/
noncomputable def steinerUnaryLateHubLegsClock : Polynomial ℕ := Polynomial.C 4*Polynomial.X+Polynomial.C 12

private def hubLegOnHit {n : ℕ} (demand : HubLegArc n) (vertex : Fin n) :
    let reply := steinerUnaryLateIntervalRouteReply (.hub vertex) []
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    HubLegRun (steinerUnaryLateHubLegsStart reply archive)
      (steinerUnaryLateHubLegsHalted reply archive (encodeSteinerUnaryCutRowStream [(demand.1,vertex)])
        (encodeSteinerUnaryCutRowStream [(vertex,demand.2)])) (steinerUnaryLateHubLegsClock.eval (reply.length+archive.length)) := by
  intro reply archive
  let source := demand.1.val
  let target := hubLegField demand.2.val
  let hub := vertex.val
  let T := hubLegTapes reply archive [] [] [] []
  have gate : HubLegRun (steinerUnaryLateHubLegsStart reply archive) (hubLegCfg (some (.copy false)) T) 1 := hubLegOne rfl
  have demandCopy := hubLegCopyRun false reply archive [] []
  have arch : archive.reverse=hubLegTallies source++hubLegEnd::target := by
    simp only [archive,List.reverse_reverse]
    change hubLegField source++target=_
    simp only [hubLegField,List.append_assoc,List.singleton_append]
  change HubLegRun (hubLegCfg (some (.copy false)) T)
    (hubLegCfg (some .separate) (hubLegTapes reply archive [] (archive.reverse++[]) [] [])) (2*archive.length+2) at demandCopy
  rw [List.append_nil,arch] at demandCopy
  have separate := hubLegSeparate reply archive source target
  have replyCopy := hubLegCopyRun true reply archive target (hubLegTallies source)
  have replyWord : reply.reverse=hubLegBoundary::hubLegEnd::(hubLegTallies hub++[hubLegTag]) := by
    change (hubLegTag::(hubLegField hub++[hubLegBoundary])).reverse=_
    simp only [hubLegField,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.reverse_replicate,
      List.singleton_append,List.append_assoc]
    rfl
  change HubLegRun (hubLegCfg (some (.copy true)) (hubLegTapes reply archive [] target [] (hubLegTallies source)))
    (hubLegCfg (some .ends) (hubLegTapes reply archive [] target reply.reverse (hubLegTallies source))) (2*reply.length+2) at replyCopy
  rw [replyWord] at replyCopy
  have ends := hubLegEnds reply archive target (hubLegTallies hub++[hubLegTag]) (hubLegTallies source)
  have digits := hubLegDigits reply archive hub (hubLegTallies source) [hubLegEnd] (hubLegEnd::target)
  have targetShape : hubLegTallies hub++hubLegEnd::target=hubLegField hub++target := by
    simp only [hubLegField,List.append_assoc,List.singleton_append]
  rw [targetShape] at digits
  have emit := hubLegDeliver reply archive (hubLegEnd::hubLegField hub) (hubLegField hub++target) (hubLegTallies source)
  have all := hubLegThen (hubLegThen (hubLegThen (hubLegThen (hubLegThen (hubLegThen gate demandCopy) separate) replyCopy) ends) digits) emit
  have left : (hubLegTallies source).reverse++hubLegEnd::hubLegField hub=encodeSteinerUnaryCutRowStream [(demand.1,vertex)] := by
    simp only [hubLegTallies,List.reverse_replicate,hubLegEncode]
    simp only [hubLegField,List.append_assoc,List.singleton_append]
    rfl
  have right : hubLegField hub++target=encodeSteinerUnaryCutRowStream [(vertex,demand.2)] :=
    (hubLegEncode (vertex,demand.2)).symm
  rw [left,right] at all
  have sourceWidth : source≤archive.length := by
    have width := congrArg List.length arch
    simp only [hubLegTallies,List.length_reverse,List.length_append,List.length_replicate,List.length_cons] at width
    omega
  have hubWidth : hub≤reply.length := by
    have width := congrArg List.length replyWord
    simp only [hubLegTallies,List.length_reverse,List.length_append,List.length_replicate,List.length_cons] at width
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 1+(2*archive.length+2)+(source+1)+(2*reply.length+2)+1+(hub+1)+((hubLegTallies source).length+2)≤_
  simp only [hubLegTallies,List.length_replicate,steinerUnaryLateHubLegsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Match the late router on hub hits, thin requests, missed thick requests, and exhausted seed replies. -/
noncomputable def steinerUnaryLateHubLegsMachine_run {n : ℕ} (demand : HubLegArc n) (route : Option (SteinerLateIntervalRoute n)) :
    let reply := (route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD []
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let legs := steinerUnaryLateHubLegRows demand route
    HubLegRun (steinerUnaryLateHubLegsStart reply archive)
      (steinerUnaryLateHubLegsHalted reply archive (encodeSteinerUnaryCutRowStream legs.1) (encodeSteinerUnaryCutRowStream legs.2))
      (steinerUnaryLateHubLegsClock.eval (reply.length+archive.length)) := by
  intro reply archive legs
  have skip (different : reply.head?≠some hubLegTag) : HubLegRun (steinerUnaryLateHubLegsStart reply archive)
      (steinerUnaryLateHubLegsHalted reply archive [] []) (steinerUnaryLateHubLegsClock.eval (reply.length+archive.length)) := by
    have none := hubLegNoHit reply archive different
    refine ⟨none.toEvalsTo,none.steps_le_m.trans ?_⟩
    simp [steinerUnaryLateHubLegsClock]
  cases route with
  | none => exact skip (by change (none : Option HubLegSymbol)≠some hubLegTag; decide)
  | some route =>
    cases route with
    | hub vertex => exact hubLegOnHit demand vertex
    | thin => exact skip (by change (some (.inr (.inr (.inl false))) : Option HubLegSymbol)≠some hubLegTag; decide)
    | missedThick => exact skip (by change some (steinerGraphSeedWordSymbol (some false))≠some hubLegTag; decide)

end OnlineReachabilityPreservers
