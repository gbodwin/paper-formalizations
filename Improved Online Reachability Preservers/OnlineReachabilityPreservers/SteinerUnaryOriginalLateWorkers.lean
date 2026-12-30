import OnlineReachabilityPreservers.SteinerUnaryLateInputCopies
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateGraph

/-! Execute all three native late workers on the same original graph, seed, and revealed queue. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev LateWorkersSymbol := SteinerThinTraceSymbol
private abbrev LateWorkersRaw := SteinerGraphSeedStartSymbol
private abbrev LateWorkersPorts := Fin (10+74+825+249)
private abbrev LateWorkersTapes := LateWorkersPorts → List LateWorkersSymbol
private abbrev LateWorkersThick (height : ℕ) := steinerUnaryOriginalLateThickMissReplayMachine height
private abbrev LateWorkersHub (height : ℕ) := steinerUnaryOriginalLateHubPurchasesMachine height
private abbrev LateWorkersThin (height : ℕ) := steinerUnaryOriginalLateThinPurchasesMachine height

private instance : Fintype LateWorkersSymbol := (LateWorkersThin 0).Γk₀Fin
private instance : DecidableEq LateWorkersRaw :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : DecidableEq LateWorkersSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ LateWorkersRaw))

private abbrev LateWorkersCopy := steinerUnaryLateInputCopiesMachine LateWorkersSymbol
private instance : Fintype LateWorkersCopy.Λ := LateWorkersCopy.ΛFin
private instance : Fintype (LateWorkersThick 0).Λ := (LateWorkersThick 0).ΛFin
private instance : Fintype (LateWorkersThick 0).σ := (LateWorkersThick 0).σFin
private instance : Fintype (LateWorkersHub 0).Λ := (LateWorkersHub 0).ΛFin
private instance : Fintype (LateWorkersHub 0).σ := (LateWorkersHub 0).σFin
private instance : Fintype (LateWorkersThin 0).Λ := (LateWorkersThin 0).ΛFin
private instance : Fintype (LateWorkersThin 0).σ := (LateWorkersThin 0).σFin

private inductive LateWorkersLabel where
  | copy (label : LateWorkersCopy.Λ)
  | thick (label : (LateWorkersThick 0).Λ)
  | hub (label : (LateWorkersHub 0).Λ)
  | thin (label : (LateWorkersThin 0).Λ)
  | finish
  deriving Fintype

private abbrev LateWorkersRegister := LateWorkersCopy.σ × (LateWorkersThick 0).σ × (LateWorkersHub 0).σ × (LateWorkersThin 0).σ
private abbrev LateWorkersCode := StackMachineTag.Program LateWorkersPorts LateWorkersSymbol LateWorkersLabel LateWorkersRegister
private def lateWorkersInitial : LateWorkersRegister :=
  (LateWorkersCopy.initialState,(LateWorkersThick 0).initialState,(LateWorkersHub 0).initialState,(LateWorkersThin 0).initialState)

private def lateWorkersCopySlots : Fin 10 ↪ LateWorkersPorts := Fin.castLEEmb (by decide)

/-- The two occupied input slots are mounted directly on their copies. All other slots use one bank. -/
private def lateWorkersSlots {size : ℕ} (base : ℕ) (below : 10 ≤ base) (fits : base+size≤1158)
    (rawPort queuePort : Fin size) (different : rawPort≠queuePort) (rawCopy queueCopy : Fin 10) (separate : rawCopy≠queueCopy) :
    Fin size ↪ LateWorkersPorts where
  toFun i := ⟨if i=rawPort then rawCopy.val else if i=queuePort then queueCopy.val else base+i.val,by
    have bounded := i.isLt
    have first := rawCopy.isLt
    have second := queueCopy.isLt
    split
    · omega
    · split <;> omega⟩
  inj' := by
    intro i j same
    have values := congrArg (Fin.val : LateWorkersPorts → ℕ) same
    change (if i=rawPort then rawCopy.val else if i=queuePort then queueCopy.val else base+i.val)=
      (if j=rawPort then rawCopy.val else if j=queuePort then queueCopy.val else base+j.val) at values
    have first := rawCopy.isLt
    have second := queueCopy.isLt
    have distinct : rawCopy.val≠queueCopy.val := fun eq => separate (Fin.ext eq)
    by_cases rawI : i=rawPort <;> by_cases rawJ : j=rawPort <;>
      by_cases queueI : i=queuePort <;> by_cases queueJ : j=queuePort <;>
      simp only [rawI,rawJ,queueI,queueJ,different,different.symm,ite_true,ite_false] at values <;>
      first | exact rawI.trans rawJ.symm | exact queueI.trans queueJ.symm | exact Fin.ext (by omega)

private def lateWorkersThickSlots : Fin 74 ↪ LateWorkersPorts := lateWorkersSlots 10 (by decide) (by decide) 72 67 (by decide) 2 3 (by decide)
private def lateWorkersHubSlots : Fin 825 ↪ LateWorkersPorts := lateWorkersSlots 84 (by decide) (by decide) 823 462 (by decide) 4 5 (by decide)
private def lateWorkersThinSlots : Fin 249 ↪ LateWorkersPorts := lateWorkersSlots 909 (by decide) (by decide) 82 78 (by decide) 6 7 (by decide)

private def lateWorkersCopyTag : StackMachineTag LateWorkersSymbol LateWorkersSymbol LateWorkersCopy.Λ
    LateWorkersLabel LateWorkersCopy.σ LateWorkersRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,lateWorkersInitial.2)
  readRegister := Prod.fst
  writeLabel := .copy
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateWorkersThickTag : StackMachineTag LateWorkersRaw LateWorkersSymbol (LateWorkersThick 0).Λ
    LateWorkersLabel (LateWorkersThick 0).σ LateWorkersRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (lateWorkersInitial.1,r,lateWorkersInitial.2.2)
  readRegister r := r.2.1
  writeLabel := .thick
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateWorkersHubTag : StackMachineTag LateWorkersRaw LateWorkersSymbol (LateWorkersHub 0).Λ
    LateWorkersLabel (LateWorkersHub 0).σ LateWorkersRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (lateWorkersInitial.1,lateWorkersInitial.2.1,r,lateWorkersInitial.2.2.2)
  readRegister r := r.2.2.1
  writeLabel := .hub
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateWorkersThinTag : StackMachineTag LateWorkersSymbol LateWorkersSymbol (LateWorkersThin 0).Λ
    LateWorkersLabel (LateWorkersThin 0).σ LateWorkersRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (lateWorkersInitial.1,lateWorkersInitial.2.1,lateWorkersInitial.2.2.1,r)
  readRegister r := r.2.2.2
  writeLabel := .thin
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateWorkersProgram (height : ℕ) : LateWorkersLabel → LateWorkersCode
  | .copy label => StackIndexEmbedding.statement lateWorkersCopySlots
      (lateWorkersCopyTag.returningStatement (.thick (LateWorkersThick height).main) (LateWorkersCopy.m label))
  | .thick label => StackIndexEmbedding.statement lateWorkersThickSlots
      (lateWorkersThickTag.returningStatement (.hub (LateWorkersHub height).main) ((LateWorkersThick height).m label))
  | .hub label => StackIndexEmbedding.statement lateWorkersHubSlots
      (lateWorkersHubTag.returningStatement (.thin (LateWorkersThin height).main) ((LateWorkersHub height).m label))
  | .thin label => StackIndexEmbedding.statement lateWorkersThinSlots
      (lateWorkersThinTag.returningStatement .finish ((LateWorkersThin height).m label))
  | .finish => TM2.Stmt.halt

/-- Run the missed-thick detector, both hub orientations, and the original thin purchases on the same revealed data. -/
abbrev steinerUnaryOriginalLateWorkersMachine (height : ℕ) : FinTM2 where
  K := LateWorkersPorts
  k₀ := 0
  k₁ := 1155
  Γ _ := LateWorkersSymbol
  Λ := LateWorkersLabel
  σ := LateWorkersRegister
  main := .copy LateWorkersCopy.main
  initialState := lateWorkersInitial
  m := lateWorkersProgram height

private abbrev LateWorkersHost := steinerUnaryOriginalLateWorkersMachine
private abbrev LateWorkersRun {height : ℕ} (first last : (LateWorkersHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateWorkersHost height).step first (some last) ticks

private def lateWorkersTapes (copies : Fin 10 → List LateWorkersSymbol) : LateWorkersTapes :=
  fun i => Fin.addCases (m := 10) (n := 1148) (motive := fun _ => List LateWorkersSymbol) copies (fun _ => []) i
private def lateWorkersCfg (height : ℕ) (stage : Option LateWorkersLabel) (tapes : LateWorkersTapes) : (LateWorkersHost height).Cfg :=
  ⟨stage,lateWorkersInitial,tapes⟩

/-- The only input words are the original graph and seed, and the revealed late requests. -/
def steinerUnaryOriginalLateWorkersStart (height : ℕ) (raw queue : List LateWorkersRaw) : (LateWorkersHost height).Cfg :=
  lateWorkersCfg height (some (.copy LateWorkersCopy.main))
    (lateWorkersTapes (steinerUnaryLateInputCopiesStart LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk)

/-- The actual native entry reads just the raw graph-and-seed word and the reveal queue. -/
theorem steinerUnaryOriginalLateWorkersStart_fields (height : ℕ) (raw queue : List LateWorkersRaw) (i : Fin 1158) :
    (steinerUnaryOriginalLateWorkersStart height raw queue).stk i=
      if i=0 then raw.map Sum.inr else if i=1 then queue.map Sum.inr else [] := by
  let before := (steinerUnaryLateInputCopiesStart LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk
  change lateWorkersTapes before i=_
  refine Fin.addCases (m := 10) (n := 1148) ?_ ?_ i
  · intro j
    fin_cases j <;> rfl
  · intro j
    have no0 : Fin.natAdd 10 j≠(0 : Fin 1158) := by
      intro same
      have atZero := congrArg (Fin.val : Fin 1158 → ℕ) same
      change 10+j.val=0 at atZero
      omega
    have no1 : Fin.natAdd 10 j≠(1 : Fin 1158) := by
      intro same
      have atOne := congrArg (Fin.val : Fin 1158 → ℕ) same
      change 10+j.val=1 at atOne
      omega
    simp only [lateWorkersTapes,Fin.addCases_right,ite_eq_right no0,ite_eq_right no1]

private noncomputable def lateWorkersAfterCopies (raw queue : List LateWorkersRaw) : LateWorkersTapes :=
  lateWorkersTapes (steinerUnaryLateInputCopiesHalted LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk
private noncomputable def lateWorkersAfterThick (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) : LateWorkersTapes :=
  StackIndexEmbedding.tapesAt lateWorkersThickSlots (fun i => (thick.stk i).map Sum.inr) (lateWorkersAfterCopies raw queue)
private noncomputable def lateWorkersAfterHub (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg) : LateWorkersTapes :=
  StackIndexEmbedding.tapesAt lateWorkersHubSlots (fun i => (hub.stk i).map Sum.inr) (lateWorkersAfterThick height raw queue thick)

/-- Keep all three exact returns. The marker and purchase streams occupy separate live tapes. -/
noncomputable def steinerUnaryOriginalLateWorkersHalted (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg) (thin : (LateWorkersThin height).Cfg) :
    (LateWorkersHost height).Cfg :=
  lateWorkersCfg height none (StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub))

private def lateWorkersThen {height : ℕ} {first middle last : (LateWorkersHost height).Cfg} {x y : ℕ}
    (before : LateWorkersRun first middle x) (after : LateWorkersRun middle last y) : LateWorkersRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def lateWorkersInputPair {A : Type} {count : ℕ} (rawPort queuePort : Fin count)
    (raw queue : List A) (i : Fin count) : List A :=
  if i=rawPort then raw else if i=queuePort then queue else []

private theorem lateWorkersInputBlank {A : Type} {count : ℕ} (rawPort queuePort : Fin count)
    (raw queue : List A) (i : Fin count) (otherRaw : i.val≠rawPort.val) (otherQueue : i.val≠queuePort.val) :
    lateWorkersInputPair rawPort queuePort raw queue i=[] := by
  rw [lateWorkersInputPair,ite_eq_right (fun eq => otherRaw (congrArg Fin.val eq)),
    ite_eq_right (fun eq => otherQueue (congrArg Fin.val eq))]

private theorem lateWorkersThickStart (height : ℕ) (raw queue : List LateWorkersRaw) :
    (steinerUnaryOriginalLateThickMissReplayStart height raw queue [] []).stk=lateWorkersInputPair 72 67 raw queue := by
  let low : Fin 72 → List LateWorkersRaw :=
    fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw) (fun _ : Fin 66 => [])
      (![[],queue,[],[],[],[]] : Fin 6 → List LateWorkersRaw) i
  funext p
  change Fin.addCases (motive := fun _ => List LateWorkersRaw) low (![raw,[]] : Fin 2 → List LateWorkersRaw) p=_
  refine Fin.addCases (m := 72) (n := 2) ?_ ?_ p
  · intro i
    refine Fin.addCases (m := 66) (n := 6) ?_ ?_ i
    · intro j
      simp only [Fin.addCases_left,low]
      exact (lateWorkersInputBlank 72 67 raw queue _ (by change j.val≠72; omega) (by change j.val≠67; omega)).symm
    · intro j
      fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lateWorkersHubStart (height : ℕ) (raw queue : List LateWorkersRaw) :
    (steinerUnaryOriginalLateHubPurchasesStart height raw queue).stk=lateWorkersInputPair 823 462 raw queue := by
  let start : Fin 468 → List LateWorkersRaw := fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw)
    (fun _ : Fin 462 => []) (![queue,[],[],[],[],[]] : Fin 6 → List LateWorkersRaw) i
  let purchase : Fin 355 → List LateWorkersRaw :=
    fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw) (fun _ : Fin 353 => [])
      (![[],[]] : Fin 2 → List LateWorkersRaw) i
  let middle : Fin 823 → List LateWorkersRaw := fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw) start purchase i
  funext p
  change Fin.addCases (motive := fun _ => List LateWorkersRaw) middle (![raw,[]] : Fin 2 → List LateWorkersRaw) p=_
  refine Fin.addCases (m := 823) (n := 2) ?_ ?_ p
  · intro i
    refine Fin.addCases (m := 468) (n := 355) ?_ ?_ i
    · intro p
      refine Fin.addCases (m := 462) (n := 6) ?_ ?_ p
      · intro j
        simp only [Fin.addCases_left,middle,start]
        exact (lateWorkersInputBlank 823 462 raw queue _ (by change j.val≠823; omega) (by change j.val≠462; omega)).symm
      · intro j
        fin_cases j <;> rfl
    · intro j
      have blank : purchase j=[] := by
        refine Fin.addCases (m := 353) (n := 2) ?_ ?_ j <;> intro t
        · simp only [purchase,Fin.addCases_left]
        · fin_cases t <;> rfl
      simp only [Fin.addCases_left,middle,Fin.addCases_right,blank]
      exact (lateWorkersInputBlank 823 462 raw queue _ (by change 468+j.val≠823; omega) (by change 468+j.val≠462; omega)).symm
  · intro i
    fin_cases i <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lateWorkersThinStart (height : ℕ) (raw queue : List LateWorkersRaw) :
    (steinerUnaryOriginalLateThinPurchasesStart height raw queue).stk=
      lateWorkersInputPair 82 78 (raw.map Sum.inr) (queue.map Sum.inr) := by
  let fields (p : Fin 16) : List LateWorkersRaw := if p=7 then [] else if p=12 then queue else if p=14 then [] else []
  let selection : Fin 82 → List LateWorkersRaw := fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw) (fun _ : Fin 66 => []) fields i
  let copied : Fin 86 → List LateWorkersRaw := fun i => Fin.addCases (motive := fun _ => List LateWorkersRaw) selection (![raw,[],[],[]] : Fin 4 → List LateWorkersRaw) i
  let inactive (p : Fin 158) : List LateWorkersSymbol := if p.val=146 then [] else []
  let phase : Fin 244 → List LateWorkersSymbol := fun i => Fin.addCases (motive := fun _ => List LateWorkersSymbol) (fun p => (copied p).map Sum.inr) inactive i
  funext p
  change Fin.addCases (motive := fun _ => List LateWorkersSymbol) phase (fun _ : Fin 5 => []) p=_
  refine Fin.addCases (m := 244) (n := 5) ?_ ?_ p
  · intro i
    refine Fin.addCases (m := 86) (n := 158) ?_ ?_ i
    · intro q
      refine Fin.addCases (m := 82) (n := 4) ?_ ?_ q
      · intro r
        refine Fin.addCases (m := 66) (n := 16) ?_ ?_ r
        · intro j
          simp only [phase,copied,selection,Fin.addCases_left,List.map_nil]
          exact (lateWorkersInputBlank 82 78 (raw.map Sum.inr) (queue.map Sum.inr) _
            (by change j.val≠82; omega) (by change j.val≠78; omega)).symm
        · intro j
          fin_cases j <;> rfl
      · intro j
        fin_cases j <;> rfl
    · intro j
      simp only [phase,Fin.addCases_left,Fin.addCases_right,inactive,ite_self]
      exact (lateWorkersInputBlank 82 78 (raw.map Sum.inr) (queue.map Sum.inr) _
        (by change 86+j.val≠82; omega) (by change 86+j.val≠78; omega)).symm
  · intro i
    simp only [Fin.addCases_right]
    exact (lateWorkersInputBlank 82 78 (raw.map Sum.inr) (queue.map Sum.inr) _
      (by change 244+i.val≠82; omega) (by change 244+i.val≠78; omega)).symm

private theorem lateWorkersMountSame {iCount : ℕ} (slots : Fin iCount ↪ LateWorkersPorts)
    (incoming : Fin iCount → List LateWorkersSymbol) (ambient : LateWorkersTapes)
    (aligned : ∀ i, incoming i=ambient (slots i)) :
    StackIndexEmbedding.tapesAt slots incoming ambient=ambient := by
  funext p
  by_cases mapped : ∃ i,slots i=p
  · obtain ⟨i,rfl⟩ := mapped
    rw [StackIndexEmbedding.tapesAt_image,aligned]
  · exact StackIndexEmbedding.tapesAt_extra slots incoming ambient (fun i eq => mapped ⟨i,eq⟩)

private theorem lateWorkersCopy_tapes (low : Fin 10 → List LateWorkersSymbol) :
    StackIndexEmbedding.tapesAt lateWorkersCopySlots low (fun _ => [])=lateWorkersTapes low := by
  funext p
  refine Fin.addCases (m := 10) (n := 1148) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt lateWorkersCopySlots low (fun _ => []) (lateWorkersCopySlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateWorkersTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateWorkersTapes,Fin.addCases_right]
    · intro j eq
      have val := congrArg (Fin.val : LateWorkersPorts → ℕ) eq
      change j.val=10+i.val at val
      omega

private theorem lateWorkersAboveCopies (low : Fin 10 → List LateWorkersSymbol) (p : LateWorkersPorts) (above : 10 ≤ p.val) :
    lateWorkersTapes low p=[] := by
  refine Fin.addCases (m := 10) (n := 1148) (motive := fun p => 10 ≤ p.val → lateWorkersTapes low p=[]) ?_ ?_ p above
  · intro i h
    change 10 ≤ i.val at h
    omega
  · intro i _
    simp only [lateWorkersTapes,Fin.addCases_right]

private theorem lateWorkersBeforeBank {size : ℕ} (base : ℕ) (below : 10 ≤ base) (fits : base+size≤1158)
    (rawPort queuePort : Fin size) (distinct : rawPort≠queuePort)
    (rawCopy queueCopy : Fin 10) (separate : rawCopy≠queueCopy)
    (table : Fin 10 → List LateWorkersSymbol) (raw queue : List LateWorkersSymbol)
    (hasRaw : table rawCopy=raw) (hasQueue : table queueCopy=queue) (i : Fin size) :
    lateWorkersTapes table (lateWorkersSlots base below fits rawPort queuePort distinct rawCopy queueCopy separate i)=
      lateWorkersInputPair rawPort queuePort raw queue i := by
  let slots := lateWorkersSlots base below fits rawPort queuePort distinct rawCopy queueCopy separate
  change lateWorkersTapes table (slots i)=_
  by_cases inRaw : i=rawPort
  · subst i
    have location : slots rawPort=Fin.castAdd 1148 rawCopy := by
      apply Fin.ext
      change (if rawPort=rawPort then rawCopy.val else if rawPort=queuePort then queueCopy.val else base+rawPort.val)=rawCopy.val
      rw [ite_eq_left rfl]
    rw [location,lateWorkersTapes,Fin.addCases_left,hasRaw,lateWorkersInputPair,ite_eq_left rfl]
  · by_cases inQueue : i=queuePort
    · subst i
      have location : slots queuePort=Fin.castAdd 1148 queueCopy := by
        apply Fin.ext
        change (if queuePort=rawPort then rawCopy.val else if queuePort=queuePort then queueCopy.val else base+queuePort.val)=queueCopy.val
        rw [ite_eq_right inRaw,ite_eq_left rfl]
      rw [location,lateWorkersTapes,Fin.addCases_left,hasQueue,lateWorkersInputPair,ite_eq_right inRaw,ite_eq_left rfl]
    · have above : 10≤(slots i).val := by
        change 10≤(if i=rawPort then rawCopy.val else if i=queuePort then queueCopy.val else base+i.val)
        rw [ite_eq_right inRaw,ite_eq_right inQueue]
        omega
      rw [lateWorkersAboveCopies table _ above,lateWorkersInputPair,ite_eq_right inRaw,ite_eq_right inQueue]

private theorem lateWorkersBankDisjoint {left right : ℕ} (aBase bBase : ℕ)
    (belowA : 10 ≤ aBase) (belowB : 10 ≤ bBase) (fitsA : aBase+left≤1158) (fitsB : bBase+right≤1158)
    (apart : aBase+left ≤ bBase)
    (ar aq : Fin left) (br bq : Fin right) (differentA : ar≠aq) (differentB : br≠bq)
    (ra qa rb qb : Fin 10) (diffA : ra≠qa) (diffB : rb≠qb)
    (first : ra.val<qa.val) (middle : qa.val<rb.val) (last : rb.val<qb.val)
    (i : Fin left) (j : Fin right) :
    lateWorkersSlots aBase belowA fitsA ar aq differentA ra qa diffA i≠lateWorkersSlots bBase belowB fitsB br bq differentB rb qb diffB j := by
  intro same
  have values := congrArg (Fin.val : LateWorkersPorts → ℕ) same
  change (if i=ar then ra.val else if i=aq then qa.val else aBase+i.val)=
    (if j=br then rb.val else if j=bq then qb.val else bBase+j.val) at values
  have sizeI := i.isLt
  have inRa := ra.isLt
  have inQa := qa.isLt
  have inRb := rb.isLt
  have inQb := qb.isLt
  by_cases aRaw : i=ar <;> by_cases aQueue : i=aq <;> by_cases bRaw : j=br <;> by_cases bQueue : j=bq <;>
    simp only [aRaw,aQueue,bRaw,bQueue,differentA,differentA.symm,differentB,differentB.symm,ite_true,ite_false] at values <;> omega

private theorem lateWorkersThickHubApart (i : Fin 74) (j : Fin 825) : lateWorkersThickSlots i≠lateWorkersHubSlots j :=
  lateWorkersBankDisjoint 10 84 (by decide) (by decide) (by decide) (by decide) (by decide) 72 67 823 462 (by decide) (by decide)
    2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) i j

private theorem lateWorkersThickThinApart (i : Fin 74) (j : Fin 249) : lateWorkersThickSlots i≠lateWorkersThinSlots j :=
  lateWorkersBankDisjoint 10 909 (by decide) (by decide) (by decide) (by decide) (by decide) 72 67 82 78 (by decide) (by decide)
    2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) i j

private theorem lateWorkersHubThinApart (i : Fin 825) (j : Fin 249) : lateWorkersHubSlots i≠lateWorkersThinSlots j :=
  lateWorkersBankDisjoint 84 909 (by decide) (by decide) (by decide) (by decide) (by decide) 823 462 82 78 (by decide) (by decide)
    4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) i j

private theorem lateWorkersInputPair_map {s : ℕ} (r q i : Fin s) (raw queue : List LateWorkersRaw) :
    (lateWorkersInputPair r q raw queue i).map (Sum.inr : LateWorkersRaw → LateWorkersSymbol)=
      lateWorkersInputPair r q (raw.map Sum.inr) (queue.map Sum.inr) i := by
  unfold lateWorkersInputPair
  split
  · rfl
  · split <;> rfl

private theorem lateWorkersThickAligned (height : ℕ) (raw queue : List LateWorkersRaw) (i : Fin 74) :
    ((steinerUnaryOriginalLateThickMissReplayStart height raw queue [] []).stk i).map (Sum.inr : LateWorkersRaw → LateWorkersSymbol)=
      lateWorkersAfterCopies raw queue (lateWorkersThickSlots i) := by
  rw [lateWorkersThickStart,lateWorkersInputPair_map]
  exact (lateWorkersBeforeBank 10 (by decide) (by decide) 72 67 (by decide) 2 3 (by decide)
    (steinerUnaryLateInputCopiesHalted LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk
    (raw.map Sum.inr) (queue.map Sum.inr) rfl rfl i).symm

private theorem lateWorkersHubAligned (height : ℕ) (raw queue : List LateWorkersRaw) (thick : (LateWorkersThick height).Cfg) (i : Fin 825) :
    ((steinerUnaryOriginalLateHubPurchasesStart height raw queue).stk i).map (Sum.inr : LateWorkersRaw → LateWorkersSymbol)=
      lateWorkersAfterThick height raw queue thick (lateWorkersHubSlots i) := by
  rw [lateWorkersHubStart,lateWorkersInputPair_map,lateWorkersAfterThick,StackIndexEmbedding.tapesAt_extra]
  · exact (lateWorkersBeforeBank 84 (by decide) (by decide) 823 462 (by decide) 4 5 (by decide)
      (steinerUnaryLateInputCopiesHalted LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk
      (raw.map Sum.inr) (queue.map Sum.inr) rfl rfl i).symm
  · exact fun j => lateWorkersThickHubApart j i

private theorem lateWorkersThinAligned (height : ℕ) (raw queue : List LateWorkersRaw) (thick : (LateWorkersThick height).Cfg)
    (hub : (LateWorkersHub height).Cfg) (i : Fin 249) :
    (steinerUnaryOriginalLateThinPurchasesStart height raw queue).stk i=
      lateWorkersAfterHub height raw queue thick hub (lateWorkersThinSlots i) := by
  rw [lateWorkersThinStart,lateWorkersAfterHub,StackIndexEmbedding.tapesAt_extra]
  · rw [lateWorkersAfterThick,StackIndexEmbedding.tapesAt_extra]
    · exact (lateWorkersBeforeBank 909 (by decide) (by decide) 82 78 (by decide) 6 7 (by decide)
        (steinerUnaryLateInputCopiesHalted LateWorkersSymbol (raw.map Sum.inr) (queue.map Sum.inr)).stk
        (raw.map Sum.inr) (queue.map Sum.inr) rfl rfl i).symm
    · exact fun j => lateWorkersThickThinApart j i
  · exact fun j => lateWorkersHubThinApart j i

/-- A single polynomial pays for the copies and each worker on the same two original input lengths. -/
noncomputable def steinerUnaryOriginalLateWorkersClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.C 9*Polynomial.X+Polynomial.C 19+steinerUnaryOriginalLateThickMissReplayClock height+
    steinerUnaryOriginalLateHubPurchasesClock height+steinerUnaryOriginalLateThinPurchasesClock height+Polynomial.C 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private noncomputable def lateWorkersCopyRun (height : ℕ) (raw queue : List LateWorkersRaw) :
    LateWorkersRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (lateWorkersCfg height (some (.thick (LateWorkersThick height).main)) (lateWorkersAfterCopies raw queue))
      (9*(raw.length+queue.length)+19) := by
  let R := raw.map (Sum.inr : LateWorkersRaw → LateWorkersSymbol)
  let Q := queue.map (Sum.inr : LateWorkersRaw → LateWorkersSymbol)
  let first := steinerUnaryLateInputCopiesStart LateWorkersSymbol R Q
  let last := steinerUnaryLateInputCopiesHalted LateWorkersSymbol R Q
  let next := LateWorkersLabel.thick (LateWorkersThick height).main
  let mount := StackIndexEmbedding.mountedReturn lateWorkersCopySlots lateWorkersCopyTag next (fun _ => [])
  have run := StackIndexEmbedding.mountedReturn_run lateWorkersCopySlots lateWorkersCopyTag next (fun _ => [])
    (base := LateWorkersCopy.m) (host := lateWorkersProgram height) (fun _ => rfl)
    (steinerUnaryLateInputCopiesMachine_run LateWorkersSymbol R Q)
  change LateWorkersRun (mount first) (mount last) _ at run
  have enter : mount first=steinerUnaryOriginalLateWorkersStart height raw queue := by
    apply congrArg (fun t : LateWorkersTapes =>
      (⟨some (.copy LateWorkersCopy.main),lateWorkersInitial,t⟩ : (LateWorkersHost height).Cfg))
    change StackIndexEmbedding.tapesAt lateWorkersCopySlots (fun i => (first.stk i).map id) (fun _ => [])=_
    simp only [List.map_id]
    exact lateWorkersCopy_tapes first.stk
  have leave : mount last=lateWorkersCfg height (some next) (lateWorkersAfterCopies raw queue) := by
    apply congrArg (fun t : LateWorkersTapes => (⟨some next,lateWorkersInitial,t⟩ : (LateWorkersHost height).Cfg))
    change StackIndexEmbedding.tapesAt lateWorkersCopySlots (fun i => (last.stk i).map id) (fun _ => [])=_
    simp only [List.map_id]
    exact lateWorkersCopy_tapes last.stk
  rw [enter,leave] at run
  simpa only [R,Q,List.length_map] using run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private noncomputable def lateWorkersThickRun {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    let result := steinerUnaryOriginalLateThickMissReplayHalted height raw
      (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
        (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
    LateWorkersRun (lateWorkersCfg height (some (.thick (LateWorkersThick height).main)) (lateWorkersAfterCopies raw queue))
      (lateWorkersCfg height (some (.hub (LateWorkersHub height).main)) (lateWorkersAfterThick height raw queue result))
      ((steinerUnaryOriginalLateThickMissReplayClock height).eval (raw.length+queue.length)) := by
  intro raw queue result
  let first := steinerUnaryOriginalLateThickMissReplayStart height raw queue [] []
  let next := LateWorkersLabel.hub (LateWorkersHub height).main
  let ambient := lateWorkersAfterCopies raw queue
  let mount := StackIndexEmbedding.mountedReturn lateWorkersThickSlots lateWorkersThickTag next ambient
  have run := StackIndexEmbedding.mountedReturn_run lateWorkersThickSlots lateWorkersThickTag next ambient
    (base := (LateWorkersThick height).m) (host := lateWorkersProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateThickMissReplayMachine_run height graph tape revealed [] [])
  change LateWorkersRun (mount first) (mount result) _ at run
  have enter : mount first=lateWorkersCfg height (some (.thick (LateWorkersThick height).main)) ambient := by
    apply congrArg (fun t : LateWorkersTapes =>
      (⟨some (.thick (LateWorkersThick height).main),lateWorkersInitial,t⟩ : (LateWorkersHost height).Cfg))
    exact lateWorkersMountSame lateWorkersThickSlots _ ambient (lateWorkersThickAligned height raw queue)
  have leave : mount result=lateWorkersCfg height (some next) (lateWorkersAfterThick height raw queue result) := rfl
  rwa [enter,leave] at run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private noncomputable def lateWorkersHubRun {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n)) (tape : List Bool)
    (thick : (LateWorkersThick height).Cfg) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    let result := steinerUnaryOriginalLateHubPurchasesHalted height raw
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
    LateWorkersRun (lateWorkersCfg height (some (.hub (LateWorkersHub height).main)) (lateWorkersAfterThick height raw queue thick))
      (lateWorkersCfg height (some (.thin (LateWorkersThin height).main)) (lateWorkersAfterHub height raw queue thick result))
      ((steinerUnaryOriginalLateHubPurchasesClock height).eval (raw.length+queue.length)) := by
  intro raw queue result
  let first := steinerUnaryOriginalLateHubPurchasesStart height raw queue
  let next := LateWorkersLabel.thin (LateWorkersThin height).main
  let ambient := lateWorkersAfterThick height raw queue thick
  let mount := StackIndexEmbedding.mountedReturn lateWorkersHubSlots lateWorkersHubTag next ambient
  have run := StackIndexEmbedding.mountedReturn_run lateWorkersHubSlots lateWorkersHubTag next ambient
    (base := (LateWorkersHub height).m) (host := lateWorkersProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateHubPurchasesMachine_run height graph tape revealed)
  change LateWorkersRun (mount first) (mount result) _ at run
  have enter : mount first=lateWorkersCfg height (some (.hub (LateWorkersHub height).main)) ambient := by
    apply congrArg (fun t : LateWorkersTapes =>
      (⟨some (.hub (LateWorkersHub height).main),lateWorkersInitial,t⟩ : (LateWorkersHost height).Cfg))
    exact lateWorkersMountSame lateWorkersHubSlots _ ambient (lateWorkersHubAligned height raw queue thick)
  have leave : mount result=lateWorkersCfg height (some next) (lateWorkersAfterHub height raw queue thick result) := rfl
  rwa [enter,leave] at run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private noncomputable def lateWorkersThinRun (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg) (output : (LateWorkersThin height).Cfg)
    (halted : output.l=none) (restored : output.var=(LateWorkersThin height).initialState) {ticks : ℕ}
    (child : EvalsToInTime (LateWorkersThin height).step (steinerUnaryOriginalLateThinPurchasesStart height raw queue) (some output) ticks) :
    LateWorkersRun (lateWorkersCfg height (some (.thin (LateWorkersThin height).main)) (lateWorkersAfterHub height raw queue thick hub))
      (steinerUnaryOriginalLateWorkersHalted height raw queue thick hub output) (ticks+1) := by
  let first := steinerUnaryOriginalLateThinPurchasesStart height raw queue
  let ambient := lateWorkersAfterHub height raw queue thick hub
  let mount := StackIndexEmbedding.mountedReturn lateWorkersThinSlots lateWorkersThinTag .finish ambient
  have native := StackIndexEmbedding.mountedReturn_run lateWorkersThinSlots lateWorkersThinTag .finish ambient
    (base := (LateWorkersThin height).m) (host := lateWorkersProgram height) (fun _ => rfl) child
  change LateWorkersRun (mount first) (mount output) _ at native
  have enter : mount first=lateWorkersCfg height (some (.thin (LateWorkersThin height).main)) ambient := by
    apply congrArg (fun t : LateWorkersTapes =>
      (⟨some (.thin (LateWorkersThin height).main),lateWorkersInitial,t⟩ : (LateWorkersHost height).Cfg))
    change StackIndexEmbedding.tapesAt lateWorkersThinSlots (fun i => (first.stk i).map id) ambient=_
    simp only [List.map_id]
    exact lateWorkersMountSame lateWorkersThinSlots first.stk ambient (lateWorkersThinAligned height raw queue thick hub)
  have returned : (mount output).l=some LateWorkersLabel.finish :=
    lateWorkersThinTag.returningConfiguration_label_of_halt .finish output halted
  have register : (mount output).var=lateWorkersInitial := by
    change lateWorkersThinTag.writeRegister output.var=_
    rw [restored]
    rfl
  have layout : (mount output).stk=StackIndexEmbedding.tapesAt lateWorkersThinSlots output.stk ambient := by
    change StackIndexEmbedding.tapesAt lateWorkersThinSlots (fun i => (output.stk i).map id) ambient=_
    simp only [List.map_id]
  have close : LateWorkersRun (mount output) (steinerUnaryOriginalLateWorkersHalted height raw queue thick hub output) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change ((mount output).l.map fun label => TM2.stepAux (lateWorkersProgram height label) (mount output).var (mount output).stk)=_
    rw [returned,register,layout]
    rfl
  rw [enter] at native
  exact lateWorkersThen native close

private abbrev LateWorkersSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- Package the two routing responses together with the already executed thin response. -/
noncomputable def steinerUnaryOriginalLateWorkersAnswerWithThin {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) (thin : (LateWorkersThin height).Cfg) : (LateWorkersHost height).Cfg :=
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let queue := encodeSteinerUnaryCutRowStream revealed
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
  steinerUnaryOriginalLateWorkersHalted height raw queue thick hub thin

set_option maxRecDepth 4096 in
/-- Mount the actual thin computation, with the same raw input and reveal order as the routing workers. -/
noncomputable def steinerUnaryOriginalLateWorkersMachine_run_withThin {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) (thin : (LateWorkersThin height).Cfg) (halted : thin.l=none)
    (restored : thin.var=(LateWorkersThin height).initialState) {ticks : ℕ}
    (child :
      EvalsToInTime (LateWorkersThin height).step
        (steinerUnaryOriginalLateThinPurchasesStart height (encodeSteinerUnaryGraphSeedStart graph tape) (encodeSteinerUnaryCutRowStream revealed))
        (some thin) ticks) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    let size := raw.length+queue.length
    LateWorkersRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (steinerUnaryOriginalLateWorkersAnswerWithThin height graph revealed tape thin)
      (9*size+19+(steinerUnaryOriginalLateThickMissReplayClock height).eval size+
        (steinerUnaryOriginalLateHubPurchasesClock height).eval size+(ticks+1)) := by
  intro raw queue size
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
  have copy := lateWorkersCopyRun height raw queue
  have misses := lateWorkersThickRun height graph revealed tape
  have cached := lateWorkersHubRun height graph revealed tape thick
  have rounded := lateWorkersThinRun height raw queue thick hub thin halted restored child
  exact lateWorkersThen (lateWorkersThen (lateWorkersThen copy misses) cached) rounded

/-- The genuine native computation from an accepted original seed returns its three chronological worker responses. -/
noncomputable def steinerUnaryOriginalLateWorkersAnswer {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape external : List Bool) (seed : LateWorkersSeed graph.toFinset height) : (LateWorkersHost height).Cfg :=
  steinerUnaryOriginalLateWorkersAnswerWithThin height graph revealed tape
    (steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed)

set_option maxRecDepth 4096 in
/-- All three actual late workers terminate from the original fields in polynomial time at fixed height. -/
noncomputable def steinerUnaryOriginalLateWorkersMachine_run {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : LateWorkersSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let tape := List.ofFn bits++external
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    LateWorkersRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed)
      ((steinerUnaryOriginalLateWorkersClock height).eval (raw.length+queue.length)) := by
  intro tape raw queue
  let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
  have purchases := steinerUnaryOriginalLateThinPurchasesMachine_run height graph bits external seed decoded revealed
  have all := steinerUnaryOriginalLateWorkersMachine_run_withThin height graph revealed tape thin rfl rfl purchases
  simp only [steinerUnaryOriginalLateWorkersClock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
  exact all

/-- The live output words are taken from the actual thick, hub and thin return tapes. -/
theorem steinerUnaryOriginalLateWorkersHalted_tapes (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg) (thin : (LateWorkersThin height).Cfg) :
    let output := steinerUnaryOriginalLateWorkersHalted height raw queue thick hub thin
    output.stk 76=(thick.stk 66).map Sum.inr ∧ output.stk 795=(hub.stk 711).map Sum.inr ∧ output.stk 1155=thin.stk 246 := by
  intro out
  change StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub)
      (lateWorkersThickSlots 66)=_ ∧
    StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub)
      (lateWorkersHubSlots 711)=_ ∧
    StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub)
      (lateWorkersThinSlots 246)=_
  refine ⟨?_,?_,?_⟩
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => (lateWorkersThickThinApart 66 j).symm),
      lateWorkersAfterHub,StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => (lateWorkersThickHubApart 66 j).symm),
      lateWorkersAfterThick,StackIndexEmbedding.tapesAt_image]
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => (lateWorkersHubThinApart 711 j).symm),
      lateWorkersAfterHub,StackIndexEmbedding.tapesAt_image]
  · rw [StackIndexEmbedding.tapesAt_image]


/-- The thin worker's seed status remains available for the complete online controller. -/
theorem steinerUnaryOriginalLateWorkersHalted_status (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg) (thin : (LateWorkersThin height).Cfg) :
    (steinerUnaryOriginalLateWorkersHalted height raw queue thick hub thin).stk 999=thin.stk 90 := by
  change StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub)
    (lateWorkersThinSlots 90)=_
  rw [StackIndexEmbedding.tapesAt_image]

/-- The original-input worker's actual output words encode the complete sampled late graph. -/
theorem steinerUnaryOriginalLateWorkersAnswer_graph {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : LateWorkersSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (early : EarlySteinerRule graph.toFinset) (feasible : ∀ demand ∈ revealed, Reach graph.toFinset demand.1 demand.2) :
    let tape := List.ofFn bits++external
    let out := steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed
    ∃ hubRows thinRows : List (Fin n × Fin n),
      out.stk 795=(encodeSteinerUnaryCutRowStream hubRows).map Sum.inr ∧
      out.stk 1155=encodeSteinerUnaryThinReplyFoldArcs thinRows ∧
      (if (out.stk 76).isEmpty then hubRows.toFinset∪thinRows.toFinset else graph.toFinset)=
        assembledSteiner early 0 (steinerThinThreshold n) (sampledVertices seed.1.2.1) seed.1.2.2 revealed := by
  intro tape out
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let queue := encodeSteinerUnaryCutRowStream revealed
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
  let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
  have words := steinerUnaryOriginalLateWorkersHalted_tapes height raw queue thick hub thin
  change out.stk 76=(thick.stk 66).map Sum.inr ∧ out.stk 795=(hub.stk 711).map Sum.inr ∧ out.stk 1155=thin.stk 246 at words
  obtain ⟨hubRows,thinRows,hubWord,thinWord,sameGraph⟩ :=
    steinerUnaryOriginalLateGraph_correct height graph bits external seed decoded early revealed feasible
  refine ⟨hubRows,thinRows,?_,?_,?_⟩
  · rw [words.2.1]
    exact congrArg (List.map Sum.inr) hubWord
  · rw [words.2.2]
    exact thinWord
  · rw [words.1,List.isEmpty_map]
    exact sameGraph

private theorem lateWorkersSlots_awayFromInputs {size : ℕ} (base : ℕ) (below : 10≤base)
    (fits : base+size≤1158) (rawPort queuePort : Fin size) (different : rawPort≠queuePort)
    (rawCopy queueCopy : Fin 10) (separate : rawCopy≠queueCopy)
    (rawLater : 2≤rawCopy.val) (queueLater : 2≤queueCopy.val) (p : LateWorkersPorts)
    (input : p.val<2) (i : Fin size) :
    lateWorkersSlots base below fits rawPort queuePort different rawCopy queueCopy separate i≠p := by
  intro same
  have values := congrArg (Fin.val : LateWorkersPorts → ℕ) same
  change (if i=rawPort then rawCopy.val else if i=queuePort then queueCopy.val else base+i.val)=p.val at values
  split at values
  · omega
  · split at values <;> omega

private theorem lateWorkersHalted_input (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg)
    (thin : (LateWorkersThin height).Cfg) (p : LateWorkersPorts) (input : p.val<2) :
    (steinerUnaryOriginalLateWorkersHalted height raw queue thick hub thin).stk p=lateWorkersAfterCopies raw queue p := by
  have miss (i : Fin 74) : lateWorkersThickSlots i≠p :=
    lateWorkersSlots_awayFromInputs 10 (by decide) (by decide) 72 67 (by decide) 2 3 (by decide)
      (by decide) (by decide) p input i
  have route (i : Fin 825) : lateWorkersHubSlots i≠p :=
    lateWorkersSlots_awayFromInputs 84 (by decide) (by decide) 823 462 (by decide) 4 5 (by decide)
      (by decide) (by decide) p input i
  have round (i : Fin 249) : lateWorkersThinSlots i≠p :=
    lateWorkersSlots_awayFromInputs 909 (by decide) (by decide) 82 78 (by decide) 6 7 (by decide)
      (by decide) (by decide) p input i
  change StackIndexEmbedding.tapesAt lateWorkersThinSlots thin.stk (lateWorkersAfterHub height raw queue thick hub) p=_
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ round,lateWorkersAfterHub,
    StackIndexEmbedding.tapesAt_extra _ _ _ route,lateWorkersAfterThick,StackIndexEmbedding.tapesAt_extra _ _ _ miss]

/-- Each worker consumes a copy, leaving both of the original input tapes available to its caller. -/
theorem steinerUnaryOriginalLateWorkersHalted_inputs (height : ℕ) (raw queue : List LateWorkersRaw)
    (thick : (LateWorkersThick height).Cfg) (hub : (LateWorkersHub height).Cfg)
    (thin : (LateWorkersThin height).Cfg) :
    let out := steinerUnaryOriginalLateWorkersHalted height raw queue thick hub thin
    out.stk 0=raw.map Sum.inr ∧ out.stk 1=queue.map Sum.inr := by
  constructor
  · exact (lateWorkersHalted_input height raw queue thick hub thin 0 (by decide)).trans rfl
  · exact (lateWorkersHalted_input height raw queue thick hub thin 1 (by decide)).trans rfl

/-- The complete late response leaves the two original words untouched for its caller. -/
theorem steinerUnaryOriginalLateWorkersAnswerWithThin_inputs {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) (thin : (LateWorkersThin height).Cfg) :
    let out := steinerUnaryOriginalLateWorkersAnswerWithThin height graph revealed tape thin
    out.stk 0=(encodeSteinerUnaryGraphSeedStart graph tape).map Sum.inr ∧
      out.stk 1=(encodeSteinerUnaryCutRowStream revealed).map Sum.inr :=
  steinerUnaryOriginalLateWorkersHalted_inputs height _ _ _ _ thin

end OnlineReachabilityPreservers
