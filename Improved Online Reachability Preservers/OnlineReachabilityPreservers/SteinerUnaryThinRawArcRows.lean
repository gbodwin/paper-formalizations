import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerUnaryCanonicalArcMachine
import OnlineReachabilityPreservers.SteinerUnaryLateIntervalOriginalMachine

/-! Recover canonical service arc rows without consuming the original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinRawArcSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinRawArcWord := List ThinRawArcSymbol
private abbrev ThinRawArcPorts := Fin 11
private abbrev ThinRawArcCanon := steinerUnaryCanonicalArcMachine

private instance : Fintype ThinRawArcSymbol := steinerUnaryLateIntervalOriginalMachine.Γk₀Fin
private instance : Inhabited ThinRawArcSymbol := ⟨Sum.inl ()⟩
private instance : DecidableEq ThinRawArcSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private abbrev ThinRawArcClone := steinerStackWordClone ThinRawArcSymbol
private instance : Fintype ThinRawArcClone.Λ := ThinRawArcClone.ΛFin
private instance : Fintype ThinRawArcCanon.Λ := ThinRawArcCanon.ΛFin
private instance : Fintype ThinRawArcCanon.σ := ThinRawArcCanon.σFin

private inductive ThinRawArcLabel where
  | clone (phase : ThinRawArcClone.Λ)
  | canonical (phase : ThinRawArcCanon.Λ)
  | finish
  deriving Fintype

private abbrev ThinRawArcRegister := ThinRawArcClone.σ × ThinRawArcCanon.σ
private abbrev ThinRawArcProgram :=
  StackMachineTag.Program ThinRawArcPorts ThinRawArcSymbol ThinRawArcLabel ThinRawArcRegister

private def thinRawArcCloneSlots : Fin 4 ↪ ThinRawArcPorts := ⟨![0,2,3,6],by decide⟩
private def thinRawArcCanonSlots : Fin 10 ↪ ThinRawArcPorts := Fin.natAddEmb 1
private def thinRawArcCanonEntry : ThinRawArcLabel := .canonical ThinRawArcCanon.main
private def thinRawArcWrite (symbol : SteinerArcMaskSymbol) : ThinRawArcSymbol := Sum.inr (Sum.inr symbol)

private def thinRawArcCloneTag :
    StackMachineTag ThinRawArcSymbol ThinRawArcSymbol ThinRawArcClone.Λ ThinRawArcLabel
      ThinRawArcClone.σ ThinRawArcRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,ThinRawArcCanon.initialState)
  readRegister := Prod.fst
  writeLabel := .clone
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRawArcCanonTag :
    StackMachineTag SteinerArcMaskSymbol ThinRawArcSymbol ThinRawArcCanon.Λ ThinRawArcLabel
      ThinRawArcCanon.σ ThinRawArcRegister where
  writeSymbol := thinRawArcWrite
  readSymbol
    | .inr (.inr word) => some word
    | _ => none
  writeRegister := fun r => (ThinRawArcClone.initialState,r)
  readRegister := Prod.snd
  writeLabel := .canonical
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRawArcProgram : ThinRawArcLabel → ThinRawArcProgram
  | .clone phase => StackIndexEmbedding.statement thinRawArcCloneSlots
      (thinRawArcCloneTag.returningStatement thinRawArcCanonEntry (ThinRawArcClone.m phase))
  | .canonical phase => StackIndexEmbedding.statement thinRawArcCanonSlots
      (thinRawArcCanonTag.returningStatement .finish (ThinRawArcCanon.m phase))
  | .finish => halt

/-- Clone the archived graph directly to the canonicalizer's input. -/
abbrev steinerUnaryThinRawArcRowsMachine : FinTM2 where
  K := ThinRawArcPorts
  k₀ := 0
  k₁ := 1
  Γ _ := ThinRawArcSymbol
  Λ := ThinRawArcLabel
  σ := ThinRawArcRegister
  main := .clone ThinRawArcClone.main
  initialState := (ThinRawArcClone.initialState,ThinRawArcCanon.initialState)
  m := thinRawArcProgram

private abbrev ThinRawArcHost := steinerUnaryThinRawArcRowsMachine
private abbrev ThinRawArcRun (first last : ThinRawArcHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinRawArcHost.step first (some last) time

private def thinRawArcBank (work result : ThinRawArcWord) (port : Fin 10) : ThinRawArcWord :=
  if port=0 then result else if port=5 then work else []

private def thinRawArcTapes (original : ThinRawArcWord) (bank : Fin 10 → ThinRawArcWord) :
    ThinRawArcPorts → ThinRawArcWord :=
  Fin.addCases (m := 1) (n := 10) (motive := fun _ => ThinRawArcWord)
    (fun _ => original) bank

private def thinRawArcCfg (phase : Option ThinRawArcLabel) (original work result : ThinRawArcWord) : ThinRawArcHost.Cfg :=
  ⟨phase,ThinRawArcHost.initialState,thinRawArcTapes original (thinRawArcBank work result)⟩

def steinerUnaryThinRawArcRowsStart (original : ThinRawArcWord) : ThinRawArcHost.Cfg :=
  thinRawArcCfg (some ThinRawArcHost.main) original [] []

def steinerUnaryThinRawArcRowsHalted (original canonical : ThinRawArcWord) : ThinRawArcHost.Cfg :=
  thinRawArcCfg none original [] canonical

private theorem thinRawArcMountedClone (original copied : ThinRawArcWord) :
    StackIndexEmbedding.tapesAt thinRawArcCloneSlots ![original,[],[],copied]
      (thinRawArcTapes original (thinRawArcBank [] [])) = thinRawArcTapes original (thinRawArcBank copied []) := by
  funext port
  by_cases mounted : ∃ i, thinRawArcCloneSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 4) : thinRawArcCloneSlots i ≠ port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 1) (n := 10) ?_ ?_ port outside
    · intro i _
      simp only [thinRawArcTapes,Fin.addCases_left]
    · intro i off
      have other : i≠5 := by
        intro eq
        subst i
        exact off 3 rfl
      simp only [thinRawArcTapes,Fin.addCases_right,thinRawArcBank,other,ite_false,ite_self]

private theorem thinRawArcMountedCanon (original : ThinRawArcWord) (bank : Fin 10 → ThinRawArcWord) :
    StackIndexEmbedding.tapesAt thinRawArcCanonSlots bank (fun _ => original) = thinRawArcTapes original bank := by
  funext port
  refine Fin.addCases (m := 1) (n := 10) ?_ ?_ port
  · intro j
    have off (i : Fin 10) : thinRawArcCanonSlots i ≠ Fin.castAdd 10 j := by
      intro eq
      have place := congrArg Fin.val eq
      change 1+i.val=j.val at place
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinRawArcTapes,Fin.addCases_left]
  · intro j
    change (StackIndexEmbedding.tapesAt thinRawArcCanonSlots bank _) (thinRawArcCanonSlots j)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinRawArcTapes,Fin.addCases_right]

private def thinRawArcThen {first middle last : ThinRawArcHost.Cfg} {m n : ℕ}
    (before : ThinRawArcRun first middle m) (after : ThinRawArcRun middle last n) : ThinRawArcRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinRawArcCloneRun (original : ThinRawArcWord) :
    ThinRawArcRun (steinerUnaryThinRawArcRowsStart original)
      (thinRawArcCfg (some thinRawArcCanonEntry) original original []) (3*original.length+3) := by
  let extra := thinRawArcTapes original (thinRawArcBank [] [])
  have copied := StackIndexEmbedding.mountedReturn_run thinRawArcCloneSlots thinRawArcCloneTag thinRawArcCanonEntry
    extra (base := ThinRawArcClone.m) (host := thinRawArcProgram) (fun _ => rfl) (steinerStackWordClone_run original [])
  change ThinRawArcRun ⟨some ThinRawArcHost.main,ThinRawArcHost.initialState,StackIndexEmbedding.tapesAt
      thinRawArcCloneSlots (fun i => ((![original,[],[],[]] : Fin 4 → ThinRawArcWord) i).map id) extra⟩
    ⟨some thinRawArcCanonEntry,ThinRawArcHost.initialState,StackIndexEmbedding.tapesAt thinRawArcCloneSlots
      (fun i => ((![original,[],[],original++[]] : Fin 4 → ThinRawArcWord) i).map id) extra⟩ _ at copied
  simp only [List.map_id,List.append_nil,extra,thinRawArcMountedClone] at copied
  exact copied

private theorem thinRawArcCanonStart (input : List SteinerArcMaskSymbol) :
    (fun i => ((initList ThinRawArcCanon input).stk i).map thinRawArcWrite) = thinRawArcBank (input.map thinRawArcWrite) [] := by
  funext i
  by_cases source : i=5
  · subst i
    rfl
  · simp only [initList,ThinRawArcCanon,steinerUnaryCanonicalArcMachine,thinRawArcBank,source,dite_false,
      ite_false,ite_self,List.map_nil]

private theorem thinRawArcCanonStop (result : List SteinerArcMaskSymbol) :
    (fun i => ((haltList ThinRawArcCanon result).stk i).map thinRawArcWrite) = thinRawArcBank [] (result.map thinRawArcWrite) := by
  funext i
  by_cases target : i=0
  · subst i
    rfl
  · simp only [haltList,ThinRawArcCanon,steinerUnaryCanonicalArcMachine,thinRawArcBank,target,dite_false,
      ite_false,ite_self,List.map_nil]

/-- The raw graph stays on port zero and the canonical present-arc rows
appear on port one, with no repeat rows and their endpoint order intact. -/
noncomputable def steinerUnaryThinRawArcRowsMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) :
    let original := steinerUnaryOriginalLateGraph graph
    let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinRawArcRun (steinerUnaryThinRawArcRowsStart original) (steinerUnaryThinRawArcRowsHalted original arcs)
      ((3*original.length+3)+steinerUnaryCanonicalArcTime original.length+1) := by
  intro original arcs
  let input := encodeSteinerUnaryGraphHopCodes graph
  let result := steinerUnaryCanonicalArcAnswer graph
  have child := steinerUnaryCanonicalArcMachine_run graph
  change EvalsToInTime ThinRawArcCanon.step (initList ThinRawArcCanon input)
    (some (haltList ThinRawArcCanon result)) (steinerUnaryCanonicalArcTime input.length) at child
  have canon := StackIndexEmbedding.mountedReturn_run thinRawArcCanonSlots thinRawArcCanonTag .finish
    (fun _ => original) (base := ThinRawArcCanon.m) (host := thinRawArcProgram) (fun _ => rfl) child
  change ThinRawArcRun ⟨some thinRawArcCanonEntry,ThinRawArcHost.initialState,StackIndexEmbedding.tapesAt
      thinRawArcCanonSlots (fun i => ((initList ThinRawArcCanon input).stk i).map thinRawArcWrite) (fun _ => original)⟩
    ⟨some .finish,ThinRawArcHost.initialState,StackIndexEmbedding.tapesAt
      thinRawArcCanonSlots (fun i => ((haltList ThinRawArcCanon result).stk i).map thinRawArcWrite) (fun _ => original)⟩ _ at canon
  have raw : input.map thinRawArcWrite = original := rfl
  have exactRows : result.map thinRawArcWrite = arcs := by
    change ((encodeSteinerUnaryArcRows ((steinerPresentArcQueries graph.toFinset).map steinerUnaryArcValues)).map Sum.inr).map
      thinRawArcWrite = _
    rw [List.map_map]
    rfl
  have width : input.length=original.length := by
    rw [← raw,List.length_map]
  rw [thinRawArcCanonStart,thinRawArcCanonStop,thinRawArcMountedCanon,thinRawArcMountedCanon,raw,exactRows,width] at canon
  have halt : ThinRawArcRun (thinRawArcCfg (some .finish) original [] arcs)
      (steinerUnaryThinRawArcRowsHalted original arcs) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinRawArcThen (thinRawArcThen (thinRawArcCloneRun original) canon) halt

/-- The canonicalization clock plus the linear archive copy and halt. -/
noncomputable def steinerUnaryThinRawArcRowsClock : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C 3+steinerUnaryCanonicalArcPolynomial+Polynomial.C 1

theorem steinerUnaryThinRawArcRowsClock_eval (length : ℕ) :
    steinerUnaryThinRawArcRowsClock.eval length=(3*length+3)+steinerUnaryCanonicalArcTime length+1 := by
  simp only [steinerUnaryThinRawArcRowsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,steinerUnaryCanonicalArcPolynomial_eval]

end OnlineReachabilityPreservers
