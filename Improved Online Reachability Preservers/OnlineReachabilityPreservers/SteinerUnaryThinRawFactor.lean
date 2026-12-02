import OnlineReachabilityPreservers.SteinerBinaryClippedThresholdMachine
import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerUnaryThinFactorMachine

/-! Evaluate the service factor from the original cutoff bits and vertex tally. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawFactorSymbol := SteinerGraphSeedStartSymbol
private abbrev RawFactorWord := List RawFactorSymbol
private abbrev RawFactorPorts := Fin 8

private instance : Fintype RawFactorSymbol := steinerUnaryThinFactorMachine.Γk₀Fin
private instance : Inhabited RawFactorSymbol := ⟨Sum.inl ()⟩
private instance : DecidableEq RawFactorSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private abbrev RawFactorClone := steinerStackWordClone RawFactorSymbol
private abbrev RawFactorClip := steinerBinaryClippedThresholdMachine
private abbrev RawFactorBinary := steinerUnaryBinaryWordMachine
private abbrev RawFactorFinish := steinerUnaryThinFactorMachine

private instance : Fintype RawFactorClone.Λ := RawFactorClone.ΛFin
private instance : Fintype RawFactorClip.Λ := RawFactorClip.ΛFin
private instance : Fintype RawFactorBinary.Λ := RawFactorBinary.ΛFin
private instance : Fintype RawFactorFinish.Λ := RawFactorFinish.ΛFin
private instance : Fintype RawFactorFinish.σ := RawFactorFinish.σFin

private inductive RawFactorLabel where
  | clone (dimension : Bool) (phase : RawFactorClone.Λ)
  | clip (phase : RawFactorClip.Λ)
  | binary (phase : RawFactorBinary.Λ)
  | factor (phase : RawFactorFinish.Λ)
  | finish
  deriving Fintype

private abbrev RawFactorRegister := RawFactorClone.σ × (Option Bool × RawFactorFinish.σ)
private abbrev RawFactorProgram :=
  StackMachineTag.Program RawFactorPorts RawFactorSymbol RawFactorLabel RawFactorRegister

private def rawFactorInitial : RawFactorRegister := (none,none,RawFactorFinish.initialState)
private def rawFactorBit (bit : Bool) : RawFactorSymbol := steinerGraphSeedWordSymbol (some bit)
private def rawFactorUnary (n : ℕ) : RawFactorWord := List.replicate n (rawFactorBit true)
private def rawFactorCopySlots (dimension : Bool) : Fin 4 ↪ RawFactorPorts :=
  ⟨![if dimension then 1 else 0,2,3,4],by cases dimension <;> decide⟩
private def rawFactorClipSlots : Fin 5 ↪ RawFactorPorts := ⟨![4,2,5,3,1],by decide⟩
private def rawFactorBinarySlots : Fin 4 ↪ RawFactorPorts := ⟨![4,2,3,6],by decide⟩
private def rawFactorFinishSlots : Fin 5 ↪ RawFactorPorts := ⟨![5,2,3,7,6],by decide⟩

private def rawFactorCloneTag (dimension : Bool) : StackMachineTag RawFactorSymbol RawFactorSymbol
    RawFactorClone.Λ RawFactorLabel RawFactorClone.σ RawFactorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,none,RawFactorFinish.initialState)
  readRegister := Prod.fst
  writeLabel := .clone dimension
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawFactorBitTag {L : Type} (label : L → RawFactorLabel) :
    StackMachineTag Bool RawFactorSymbol L RawFactorLabel (Option Bool) RawFactorRegister where
  writeSymbol := rawFactorBit
  readSymbol
    | .inr (.inr (.inr bit)) => bit
    | _ => none
  writeRegister := fun r => (none,r,RawFactorFinish.initialState)
  readRegister := fun r => r.2.1
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawFactorFinishTag : StackMachineTag RawFactorSymbol RawFactorSymbol RawFactorFinish.Λ
    RawFactorLabel RawFactorFinish.σ RawFactorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (none,none,r)
  readRegister := fun r => r.2.2
  writeLabel := .factor
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawFactorAfterClone (dimension : Bool) : RawFactorLabel :=
  if dimension then .binary RawFactorBinary.main else .clip RawFactorClip.main

private def rawFactorProgram : RawFactorLabel → RawFactorProgram
  | .clone dimension phase => StackIndexEmbedding.statement (rawFactorCopySlots dimension)
      ((rawFactorCloneTag dimension).returningStatement (rawFactorAfterClone dimension) (RawFactorClone.m phase))
  | .clip phase => StackIndexEmbedding.statement rawFactorClipSlots
      ((rawFactorBitTag .clip).returningStatement (.clone true RawFactorClone.main) (RawFactorClip.m phase))
  | .binary phase => StackIndexEmbedding.statement rawFactorBinarySlots
      ((rawFactorBitTag .binary).returningStatement (.factor RawFactorFinish.main) (RawFactorBinary.m phase))
  | .factor phase => StackIndexEmbedding.statement rawFactorFinishSlots
      (rawFactorFinishTag.returningStatement .finish (RawFactorFinish.m phase))
  | .finish => halt

/-- This worker clips a copy of the raw cutoff and converts a copy of the
vertex count. The two original words remain available for the service frame. -/
abbrev steinerUnaryThinRawFactorMachine : FinTM2 where
  K := RawFactorPorts
  k₀ := 0
  k₁ := 7
  Γ _ := RawFactorSymbol
  Λ := RawFactorLabel
  σ := RawFactorRegister
  main := .clone false RawFactorClone.main
  initialState := rawFactorInitial
  m := rawFactorProgram

private abbrev RawFactorHost := steinerUnaryThinRawFactorMachine
private abbrev RawFactorRun (first last : RawFactorHost.Cfg) (time : ℕ) :=
  EvalsToInTime RawFactorHost.step first (some last) time

private def rawFactorTapes (bits : List Bool) (n : ℕ)
    (copy clipped dimension factor : RawFactorWord) (port : RawFactorPorts) : RawFactorWord :=
  if port=0 then bits.map rawFactorBit
  else if port=1 then rawFactorUnary n
  else if port=4 then copy
  else if port=5 then clipped
  else if port=6 then dimension
  else if port=7 then factor
  else []

private def rawFactorCfg (label : Option RawFactorLabel) (bits : List Bool) (n : ℕ)
    (copy clipped dimension factor : RawFactorWord) : RawFactorHost.Cfg :=
  ⟨label,rawFactorInitial,rawFactorTapes bits n copy clipped dimension factor⟩

def steinerUnaryThinRawFactorStart (bits : List Bool) (n : ℕ) : RawFactorHost.Cfg :=
  rawFactorCfg (some RawFactorHost.main) bits n [] [] [] []

def steinerUnaryThinRawFactorHalted (bits : List Bool) (n : ℕ) (factor : Nat) : RawFactorHost.Cfg :=
  rawFactorCfg none bits n [] [] [] (factor.bits.map rawFactorBit)

private theorem rawFactorAgreement {K : Type} (slots : K ↪ RawFactorPorts)
    (active : K → RawFactorWord) (extra output : RawFactorPorts → RawFactorWord)
    (inside : ∀ i, active i=output (slots i))
    (outside : ∀ i, (∀ j, slots j≠i) → extra i=output i) :
    StackIndexEmbedding.tapesAt slots active extra=output := by
  funext i
  by_cases used : ∃ j, slots j=i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,inside]
  · have other (j : K) : slots j≠i := fun eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ other,outside _ other]

private theorem rawFactorMountClone (dimension : Bool) (bits : List Bool) (n : ℕ)
    (before after clipped : RawFactorWord) :
    StackIndexEmbedding.tapesAt (rawFactorCopySlots dimension)
      ![if dimension then rawFactorUnary n else bits.map rawFactorBit,[],[],after]
      (rawFactorTapes bits n before clipped [] []) = rawFactorTapes bits n after clipped [] [] := by
  apply rawFactorAgreement
  · intro i
    cases dimension <;> fin_cases i <;> rfl
  · intro i other
    have off : i ≠ 4 := fun eq => other 3 ((show rawFactorCopySlots dimension 3 = 4 by cases dimension <;> rfl).trans eq.symm)
    simp only [rawFactorTapes,off,ite_false]

private theorem rawFactorMountClip (bits : List Bool) (n : ℕ) (before copy clipped : RawFactorWord) :
    StackIndexEmbedding.tapesAt rawFactorClipSlots ![copy,[],clipped,[],rawFactorUnary n]
      (rawFactorTapes bits n before [] [] []) = rawFactorTapes bits n copy clipped [] [] := by
  apply rawFactorAgreement
  · intro i
    fin_cases i <;> rfl
  · intro i other
    have offCopy : i ≠ 4 := fun eq => other 0 ((show rawFactorClipSlots 0 = 4 from rfl).trans eq.symm)
    have offClipped : i ≠ 5 := fun eq => other 2 ((show rawFactorClipSlots 2 = 5 from rfl).trans eq.symm)
    simp only [rawFactorTapes,offCopy,offClipped,ite_false]

private theorem rawFactorMountBinary (bits : List Bool) (n : ℕ) (before copy clipped dimension : RawFactorWord) :
    StackIndexEmbedding.tapesAt rawFactorBinarySlots ![copy,[],[],dimension]
      (rawFactorTapes bits n before clipped [] []) = rawFactorTapes bits n copy clipped dimension [] := by
  apply rawFactorAgreement
  · intro i
    fin_cases i <;> rfl
  · intro i other
    have offCopy : i ≠ 4 := fun eq => other 0 ((show rawFactorBinarySlots 0 = 4 from rfl).trans eq.symm)
    have offDimension : i ≠ 6 := fun eq => other 3 ((show rawFactorBinarySlots 3 = 6 from rfl).trans eq.symm)
    simp only [rawFactorTapes,offCopy,offDimension,ite_false]

private theorem rawFactorMountFinish (bits : List Bool) (n : ℕ)
    (beforeClipped beforeDimension clipped dimension factor : RawFactorWord) :
    StackIndexEmbedding.tapesAt rawFactorFinishSlots ![clipped,[],[],factor,dimension]
      (rawFactorTapes bits n [] beforeClipped beforeDimension []) = rawFactorTapes bits n [] clipped dimension factor := by
  apply rawFactorAgreement
  · intro i
    fin_cases i <;> rfl
  · intro i other
    have offClipped : i ≠ 5 := fun eq => other 0 ((show rawFactorFinishSlots 0 = 5 from rfl).trans eq.symm)
    have offDimension : i ≠ 6 := fun eq => other 4 ((show rawFactorFinishSlots 4 = 6 from rfl).trans eq.symm)
    have offFactor : i ≠ 7 := fun eq => other 3 ((show rawFactorFinishSlots 3 = 7 from rfl).trans eq.symm)
    simp only [rawFactorTapes,offClipped,offDimension,offFactor,ite_false]

private def rawFactorThen {first middle last : RawFactorHost.Cfg} {m n : ℕ}
    (before : RawFactorRun first middle m) (after : RawFactorRun middle last n) : RawFactorRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def rawFactorCloneRun (dimension : Bool) (bits : List Bool) (n : ℕ) (clipped : RawFactorWord) :
    let src := if dimension then rawFactorUnary n else bits.map rawFactorBit
    RawFactorRun (rawFactorCfg (some (.clone dimension RawFactorClone.main)) bits n [] clipped [] [])
      (rawFactorCfg (some (rawFactorAfterClone dimension)) bits n src clipped [] []) (3*src.length+3) := by
  intro src
  let extra := rawFactorTapes bits n [] clipped [] []
  have cloned := StackIndexEmbedding.mountedReturn_run (rawFactorCopySlots dimension) (rawFactorCloneTag dimension)
    (rawFactorAfterClone dimension) extra (base := RawFactorClone.m) (host := rawFactorProgram) (fun _ => rfl)
    (steinerStackWordClone_run src [])
  change RawFactorRun
    ⟨some (.clone dimension RawFactorClone.main),rawFactorInitial,StackIndexEmbedding.tapesAt
      (rawFactorCopySlots dimension) (fun i => ((![src,[],[],[]] : Fin 4 → RawFactorWord) i).map id) extra⟩
    ⟨some (rawFactorAfterClone dimension),rawFactorInitial,StackIndexEmbedding.tapesAt
      (rawFactorCopySlots dimension) (fun i => ((![src,[],[],src++[]] : Fin 4 → RawFactorWord) i).map id) extra⟩ _ at cloned
  simp only [List.map_id,List.append_nil,src,extra,rawFactorMountClone] at cloned
  exact cloned

private noncomputable def rawFactorClipRun (bits : List Bool) (n : ℕ) :
    let τ := min n (binaryWordValue bits)
    RawFactorRun (rawFactorCfg (some (.clip RawFactorClip.main)) bits n (bits.map rawFactorBit) [] [] [])
      (rawFactorCfg (some (.clone true RawFactorClone.main)) bits n [] (rawFactorUnary τ) [] [])
      ((2*n+4)*bits.length+2) := by
  intro τ
  let extra := rawFactorTapes bits n (bits.map rawFactorBit) [] [] []
  have clipped := StackIndexEmbedding.mountedReturn_run rawFactorClipSlots (rawFactorBitTag .clip)
    (.clone true RawFactorClone.main) extra (base := RawFactorClip.m) (host := rawFactorProgram) (fun _ => rfl)
    (steinerBinaryClippedThresholdMachine_run bits n)
  change RawFactorRun ⟨some (.clip RawFactorClip.main),rawFactorInitial,StackIndexEmbedding.tapesAt
      rawFactorClipSlots (fun i => ((![bits,[],[],[],List.replicate n true] : Fin 5 → List Bool) i).map rawFactorBit) extra⟩
    ⟨some (.clone true RawFactorClone.main),rawFactorInitial,StackIndexEmbedding.tapesAt rawFactorClipSlots
      (fun i => ((![[],[],List.replicate τ true,[],List.replicate n true] : Fin 5 → List Bool) i).map rawFactorBit) extra⟩ _ at clipped
  have typedStart : (fun i => ((![bits,[],[],[],List.replicate n true] : Fin 5 → List Bool) i).map rawFactorBit) =
      ![bits.map rawFactorBit,[],[],[],rawFactorUnary n] := by
    funext i
    fin_cases i <;> try rfl
    all_goals
      change (List.replicate _ true).map rawFactorBit = _
      rw [List.map_replicate]
      rfl
  have typedStop : (fun i => ((![[],[],List.replicate τ true,[],List.replicate n true] : Fin 5 → List Bool) i).map rawFactorBit) =
      ![[],[],rawFactorUnary τ,[],rawFactorUnary n] := by
    funext i
    fin_cases i <;> try rfl
    all_goals
      change (List.replicate _ true).map rawFactorBit = _
      rw [List.map_replicate]
      rfl
  rw [typedStart,typedStop,show extra=rawFactorTapes bits n (bits.map rawFactorBit) [] [] [] from rfl,
    rawFactorMountClip,rawFactorMountClip] at clipped
  exact clipped

private noncomputable def rawFactorBinaryRun (bits : List Bool) (n : ℕ) (clipped : RawFactorWord) :
    RawFactorRun (rawFactorCfg (some (.binary RawFactorBinary.main)) bits n (rawFactorUnary n) clipped [] [])
      (rawFactorCfg (some (.factor RawFactorFinish.main)) bits n [] clipped (n.bits.map rawFactorBit) []) (4*n+2) := by
  let extra := rawFactorTapes bits n (rawFactorUnary n) clipped [] []
  have conversion := steinerUnaryBinaryWordMachine_run n
  change EvalsToInTime RawFactorBinary.step (initList RawFactorBinary (encodeSteinerUnaryProductCount n))
    (some (haltList RawFactorBinary n.bits)) (4*n+2) at conversion
  have encoded := StackIndexEmbedding.mountedReturn_run rawFactorBinarySlots (rawFactorBitTag .binary)
    (.factor RawFactorFinish.main) extra (base := RawFactorBinary.m) (host := rawFactorProgram) (fun _ => rfl) conversion
  have typedStart : (fun i => ((initList RawFactorBinary (encodeSteinerUnaryProductCount n)).stk i).map rawFactorBit) =
      ![rawFactorUnary n,[],[],[]] := by
    funext i
    fin_cases i <;> try rfl
    change (List.replicate n true).map rawFactorBit = rawFactorUnary n
    rw [List.map_replicate]
    rfl
  have typedStop : (fun i => ((haltList RawFactorBinary n.bits).stk i).map rawFactorBit) =
      ![[],[],[],n.bits.map rawFactorBit] := by
    funext i
    fin_cases i <;> rfl
  change RawFactorRun ⟨some (.binary RawFactorBinary.main),rawFactorInitial,StackIndexEmbedding.tapesAt
      rawFactorBinarySlots (fun i => ((initList RawFactorBinary (encodeSteinerUnaryProductCount n)).stk i).map rawFactorBit) extra⟩
    ⟨some (.factor RawFactorFinish.main),rawFactorInitial,StackIndexEmbedding.tapesAt
      rawFactorBinarySlots (fun i => ((haltList RawFactorBinary n.bits).stk i).map rawFactorBit) extra⟩ _ at encoded
  rw [typedStart,typedStop,show extra=rawFactorTapes bits n (rawFactorUnary n) clipped [] [] from rfl,
    rawFactorMountBinary,rawFactorMountBinary] at encoded
  exact encoded

private noncomputable def rawFactorFinishRun (bits : List Bool) (n τ : ℕ) :
    RawFactorRun (rawFactorCfg (some (.factor RawFactorFinish.main)) bits n [] (rawFactorUnary τ) (n.bits.map rawFactorBit) [])
      (rawFactorCfg (some .finish) bits n [] [] [] ((thinRoundingFactor n τ).bits.map rawFactorBit))
      (4*τ+17*n.bits.length+20) := by
  let extra := rawFactorTapes bits n [] (rawFactorUnary τ) (n.bits.map rawFactorBit) []
  have formed := StackIndexEmbedding.mountedReturn_run rawFactorFinishSlots rawFactorFinishTag .finish
    extra (base := RawFactorFinish.m) (host := rawFactorProgram) (fun _ => rfl) (steinerUnaryThinFactorMachine_run n τ)
  change RawFactorRun ⟨some (.factor RawFactorFinish.main),rawFactorInitial,StackIndexEmbedding.tapesAt rawFactorFinishSlots
      (fun i => ((![rawFactorUnary τ,[],[],[],n.bits.map rawFactorBit] : Fin 5 → RawFactorWord) i).map id) extra⟩
    ⟨some .finish,rawFactorInitial,StackIndexEmbedding.tapesAt rawFactorFinishSlots
      (fun i => ((![[],[],[],(thinRoundingFactor n τ).bits.map rawFactorBit,[]] : Fin 5 → RawFactorWord) i).map id) extra⟩ _ at formed
  simp only [List.map_id,extra,rawFactorMountFinish] at formed
  exact formed

/-- The output is the exact factor for the clipped threshold. The work
bound depends on the bit width of the supplied cutoff and on the vertex count. -/
noncomputable def steinerUnaryThinRawFactorMachine_run (bits : List Bool) (n : ℕ) :
    RawFactorRun (steinerUnaryThinRawFactorStart bits n)
      (steinerUnaryThinRawFactorHalted bits n (thinRoundingFactor n (min n (binaryWordValue bits))))
      ((2*n+7)*bits.length+28*n+31) := by
  let τ := min n (binaryWordValue bits)
  have copyCutoff := rawFactorCloneRun false bits n []
  have cutoff := rawFactorClipRun bits n
  have copyDimension := rawFactorCloneRun true bits n (rawFactorUnary τ)
  have dimension := rawFactorBinaryRun bits n (rawFactorUnary τ)
  have factor := rawFactorFinishRun bits n τ
  have finish : RawFactorRun (rawFactorCfg (some .finish) bits n [] [] [] ((thinRoundingFactor n τ).bits.map rawFactorBit))
      (steinerUnaryThinRawFactorHalted bits n (thinRoundingFactor n τ)) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have ran := rawFactorThen (rawFactorThen (rawFactorThen (rawFactorThen (rawFactorThen
    copyCutoff cutoff) copyDimension) dimension) factor) finish
  have size : n.bits.length≤n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have clipped : τ≤n := min_le_left _ _
  refine ⟨ran.toEvalsTo,ran.steps_le_m.trans ?_⟩
  change (3*(bits.map rawFactorBit).length+3)+((2*n+4)*bits.length+2)+
    (3*(rawFactorUnary n).length+3)+(4*n+2)+(4*τ+17*n.bits.length+20)+1 ≤ _
  simp only [List.length_map,rawFactorUnary,List.length_replicate,Nat.add_mul]
  omega

end OnlineReachabilityPreservers
