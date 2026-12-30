import OnlineReachabilityPreservers.SteinerUnaryThinZeroTableMachine
import OnlineReachabilityPreservers.SteinerUnaryProductMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Produce the complete dense zero-load table from the original vertex and arc counts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinDenseSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinDenseWord := List ThinDenseSymbol
private abbrev ThinDensePorts := Fin 8
private abbrev ThinDenseProduct := steinerUnaryProductMachine
private abbrev ThinDenseTable := steinerUnaryThinZeroTableMachine
private instance : Fintype ThinDenseSymbol := ThinDenseTable.Γk₀Fin
private instance : Fintype ThinDenseProduct.Λ := ThinDenseProduct.ΛFin
private instance : Fintype ThinDenseProduct.σ := ThinDenseProduct.σFin
private instance : Fintype ThinDenseTable.Λ := ThinDenseTable.ΛFin
private instance : Fintype ThinDenseTable.σ := ThinDenseTable.σFin
private instance : DecidableEq ThinDenseSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinDenseBit (b : Bool) : ThinDenseSymbol := steinerGraphSeedWordSymbol (some b)
private def thinDenseTally : ThinDenseSymbol := thinDenseBit true
private def thinDenseCount (n : ℕ) : ThinDenseWord := List.replicate n thinDenseTally

private inductive ThinDenseLabel where
  | prepare | separate | copy (second : Bool) | restore (second : Bool)
  | product (state : ThinDenseProduct.Λ) | table (state : ThinDenseTable.Λ) | finish
  deriving Fintype

private abbrev ThinDenseRegister := Option ThinDenseSymbol × ThinDenseProduct.σ × ThinDenseTable.σ
private abbrev ThinDenseCode := StackMachineTag.Program ThinDensePorts ThinDenseSymbol ThinDenseLabel ThinDenseRegister
private def thinDenseInitial : ThinDenseRegister := (none,ThinDenseProduct.initialState,ThinDenseTable.initialState)
private def thinDenseRecord (value : Option ThinDenseSymbol) : ThinDenseRegister :=
  (value,ThinDenseProduct.initialState,ThinDenseTable.initialState)
private def thinDenseNext (label : ThinDenseLabel) : ThinDenseCode := load (fun _ => thinDenseInitial) (goto fun _ => label)
private def thinDenseProductEntry : ThinDenseLabel := .product ThinDenseProduct.main
private def thinDenseTableEntry : ThinDenseLabel := .table ThinDenseTable.main

private def thinDenseCopy (second : Bool) : StackWordCopy ThinDensePorts ThinDenseSymbol ThinDenseLabel ThinDenseRegister where
  source := 6
  scratch := 7
  destination := 4
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy second
  restore := .restore second
  after := some (if second then thinDenseProductEntry else .separate)
  initial := thinDenseInitial
  record := thinDenseRecord
  read := Prod.fst
  read_record _ := rfl

private def thinDenseProductSlots : Fin 5 ↪ ThinDensePorts :=
  (Equiv.swap (0 : Fin 5) 4).toEmbedding.trans (Fin.castAddEmb 3)

private def thinDenseTableSlots : Fin 5 ↪ ThinDensePorts where
  toFun i := ⟨if i=4 then 5 else i.val,by split <;> omega⟩
  inj' := by
    intro i j same
    have values := congrArg Fin.val same
    change (if i=4 then 5 else i.val)=(if j=4 then 5 else j.val) at values
    by_cases a : i=4 <;> by_cases b : j=4
    · exact a.trans b.symm
    · simp only [ite_eq_left a,ite_eq_right b] at values
      omega
    · simp only [ite_eq_right a,ite_eq_left b] at values
      omega
    · exact Fin.ext (by simpa only [ite_eq_right a,ite_eq_right b] using values)

private def thinDenseProductTag : StackMachineTag Bool ThinDenseSymbol ThinDenseProduct.Λ ThinDenseLabel
    ThinDenseProduct.σ ThinDenseRegister where
  writeSymbol := thinDenseBit
  readSymbol
    | .inr (.inr (.inr (some b))) => some b
    | _ => none
  writeRegister product := (none,product,ThinDenseTable.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .product
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDenseTableTag : StackMachineTag ThinDenseSymbol ThinDenseSymbol ThinDenseTable.Λ ThinDenseLabel
    ThinDenseTable.σ ThinDenseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister table := (none,ThinDenseProduct.initialState,table)
  readRegister := fun r => r.2.2
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDenseProgram : ThinDenseLabel → ThinDenseCode
  | .prepare => push 4 (fun _ => thinDenseBit false) <|
      push 5 (fun _ => thinDenseTally) (thinDenseNext (.copy false))
  | .separate => push 4 (fun _ => thinDenseBit false) (thinDenseNext (.copy true))
  | .copy second => (thinDenseCopy second).scanCode
  | .restore second => (thinDenseCopy second).restorePart.code
  | .product state => StackIndexEmbedding.statement thinDenseProductSlots
    (thinDenseProductTag.returningStatement thinDenseTableEntry (ThinDenseProduct.m state))
  | .table state => StackIndexEmbedding.statement thinDenseTableSlots
    (thinDenseTableTag.returningStatement .finish (ThinDenseTable.m state))
  | .finish => load (fun _ => thinDenseInitial) halt

/-- Square the dimension natively and feed the live count to the zero-cell constructor. -/
abbrev steinerUnaryThinDenseZeroMachine : FinTM2 where
  K := ThinDensePorts
  k₀ := 6
  k₁ := 3
  Γ _ := ThinDenseSymbol
  Λ := ThinDenseLabel
  σ := ThinDenseRegister
  main := .prepare
  initialState := thinDenseInitial
  m := thinDenseProgram

private abbrev ThinDenseHost := steinerUnaryThinDenseZeroMachine
private def thinDenseTapes (count product width dimension : ThinDenseWord) : ThinDensePorts → ThinDenseWord :=
  ![count,[],[],[],product,width,dimension,[]]
private def thinDenseCfg (label : Option ThinDenseLabel) (count product width dimension : ThinDenseWord) : ThinDenseHost.Cfg :=
  ⟨label,thinDenseInitial,thinDenseTapes count product width dimension⟩
private abbrev ThinDenseRun (first last : ThinDenseHost.Cfg) (ticks : ℕ) := EvalsToInTime ThinDenseHost.step first (some last) ticks

private def thinDenseThen {first middle last : ThinDenseHost.Cfg} {x y : ℕ}
    (before : ThinDenseRun first middle x) (after : ThinDenseRun middle last y) : ThinDenseRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinDenseSetCount (a b c d new : ThinDenseWord) :
    Function.update (thinDenseTapes a b c d) 0 new=thinDenseTapes new b c d := by
  funext i; fin_cases i <;> rfl
private theorem thinDenseSetProduct (a b c d new : ThinDenseWord) :
    Function.update (thinDenseTapes a b c d) 4 new=thinDenseTapes a new c d := by
  funext i; fin_cases i <;> rfl
private theorem thinDenseSetWidth (a b c d new : ThinDenseWord) :
    Function.update (thinDenseTapes a b c d) 5 new=thinDenseTapes a b new d := by
  funext i; fin_cases i <;> rfl

/-- Supply the vertex and distinct arc counts in unary on their live tapes. -/
def steinerUnaryThinDenseZeroStart (n m : ℕ) : ThinDenseHost.Cfg :=
  thinDenseCfg (some .prepare) [] [] (thinDenseCount m) (thinDenseCount n)

private def thinDenseProductFrame (n : ℕ) : ThinDenseWord := (encodeSteinerUnaryProductRequests [(n,n)]).map thinDenseBit

private theorem thinDenseProductFrame_shape (n : ℕ) :
    thinDenseProductFrame n=thinDenseCount n++thinDenseBit false::(thinDenseCount n++[thinDenseBit false]) := by
  unfold thinDenseProductFrame
  simp only [encodeSteinerUnaryProductRequests,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (List.replicate n true++false::(List.replicate n true++[false])).map thinDenseBit = _
  simp only [thinDenseCount,thinDenseTally,List.map_append,List.map_replicate,List.map_cons,List.map_nil]

private def thinDenseCopyRun (second : Bool) (n : ℕ) (width product : ThinDenseWord) :
    ThinDenseRun (thinDenseCfg (some (.copy second)) [] product width (thinDenseCount n))
      (thinDenseCfg (some (if second then thinDenseProductEntry else .separate)) [] (thinDenseCount n++product) width (thinDenseCount n))
      (2*n+2) := by
  let chart := thinDenseTapes [] product width (thinDenseCount n)
  have run := (thinDenseCopy second).run (host := thinDenseProgram) rfl rfl (thinDenseCount n) chart rfl rfl
  change ThinDenseRun (thinDenseCfg (some (.copy second)) [] product width (thinDenseCount n))
    ⟨some (if second then thinDenseProductEntry else .separate),thinDenseInitial,
      Function.update chart 4 ((thinDenseCount n).reverse++product)⟩ (2*(thinDenseCount n).length+2) at run
  simpa only [chart,thinDenseSetProduct,thinDenseCfg,thinDenseCount,List.reverse_replicate,List.length_replicate] using run

private def thinDensePrepare (n m : ℕ) :
    ThinDenseRun (steinerUnaryThinDenseZeroStart n m)
      (thinDenseCfg (some thinDenseProductEntry) [] (thinDenseProductFrame n) (thinDenseCount (m+1)) (thinDenseCount n)) (4*n+6) := by
  let mark := thinDenseBit false
  let d := thinDenseCount n
  let w := thinDenseCount (m+1)
  have start : ThinDenseRun (steinerUnaryThinDenseZeroStart n m) (thinDenseCfg (some (.copy false)) [] [mark] w d) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some (.copy false),thinDenseInitial,
      Function.update (Function.update (thinDenseTapes [] [] (thinDenseCount m) d) 4 [mark]) 5 w⟩ : ThinDenseHost.Cfg)=_
    rw [thinDenseSetProduct,thinDenseSetWidth]
    rfl
  have left := thinDenseCopyRun false n w [mark]
  have split : ThinDenseRun (thinDenseCfg (some .separate) [] (d++[mark]) w d)
      (thinDenseCfg (some (.copy true)) [] (mark::(d++[mark])) w d) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some (.copy true),thinDenseInitial,
      Function.update (thinDenseTapes [] (d++[mark]) w d) 4 (mark::(d++[mark]))⟩ : ThinDenseHost.Cfg)=_
    rw [thinDenseSetProduct]
    rfl
  have right := thinDenseCopyRun true n w (mark::(d++[mark]))
  have all := thinDenseThen (thinDenseThen (thinDenseThen start left) split) right
  have clock : 1+(2*n+2)+1+(2*n+2)=4*n+6 := by omega
  simpa only [clock,thinDenseProductFrame_shape,mark,d,w,ite_true] using all

private noncomputable def thinDenseSquare (n m : ℕ) :
    ThinDenseRun (thinDenseCfg (some thinDenseProductEntry) [] (thinDenseProductFrame n) (thinDenseCount (m+1)) (thinDenseCount n))
      (thinDenseCfg (some thinDenseTableEntry) (thinDenseCount (n*n)) [] (thinDenseCount (m+1)) (thinDenseCount n))
      (steinerUnaryProductSteps [(n,n)]) := by
  let extra := thinDenseTapes [] [] (thinDenseCount (m+1)) (thinDenseCount n)
  have free (p : Fin 5) : extra (thinDenseProductSlots p)=[] := by fin_cases p <;> rfl
  let input := encodeSteinerUnaryProductRequests [(n,n)]
  let output := encodeSteinerUnaryProductCount (n*n)
  have product : TM2OutputsInTime ThinDenseProduct input (some output) (steinerUnaryProductSteps [(n,n)]) := by
    simpa only [input,output,steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      using steinerUnaryProductMachine_run [(n,n)]
  have opened := StackIndexEmbedding.mountedReturn_mappedSingleton thinDenseProductSlots thinDenseProductTag thinDenseTableEntry extra free
    (initList ThinDenseProduct input) 0 input thinDenseProductEntry thinDenseInitial rfl rfl (by intro i;fin_cases i <;> rfl)
  have closed := StackIndexEmbedding.mountedReturn_mappedSingleton thinDenseProductSlots thinDenseProductTag thinDenseTableEntry extra free
    (haltList ThinDenseProduct output) 4 output thinDenseTableEntry thinDenseInitial rfl rfl (by intro i;fin_cases i <;> rfl)
  have run := StackIndexEmbedding.mountedReturn_run thinDenseProductSlots thinDenseProductTag thinDenseTableEntry extra
    (host := thinDenseProgram) (fun _ => rfl) product
  rw [opened,closed] at run
  change ThinDenseRun ⟨some thinDenseProductEntry,thinDenseInitial,Function.update extra 4 (thinDenseProductFrame n)⟩
    ⟨some thinDenseTableEntry,thinDenseInitial,Function.update extra 0 ((List.replicate (n*n) true).map thinDenseBit)⟩ _ at run
  simpa only [extra,thinDenseSetProduct,thinDenseSetCount,thinDenseCfg,thinDenseCount,thinDenseTally,List.map_replicate] using run

private noncomputable def thinDenseMounted (n : ℕ) (cfg : ThinDenseTable.Cfg) : ThinDenseHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinDenseTableSlots thinDenseTableTag .finish (thinDenseTapes [] [] [] (thinDenseCount n)) cfg

/-- The filled table and saved vertex count are retained in their native configuration. -/
noncomputable def steinerUnaryThinDenseZeroHalted (n m : ℕ) : ThinDenseHost.Cfg :=
  let table := steinerUnaryThinZeroTableHalted (m+1) (steinerUnaryThinZeroTableAnswer (n*n) (m+1))
  ⟨none,thinDenseInitial,(thinDenseMounted n table).stk⟩

/-- The native output is the exact array of n² separately delimited m+1-bit zero cells. -/
theorem steinerUnaryThinDenseZeroHalted_output (n m : ℕ) :
    (steinerUnaryThinDenseZeroHalted n m).stk 3=steinerUnaryThinZeroTableAnswer (n*n) (m+1) := by
  let table := steinerUnaryThinZeroTableHalted (m+1) (steinerUnaryThinZeroTableAnswer (n*n) (m+1))
  change StackIndexEmbedding.tapesAt thinDenseTableSlots (fun i => (table.stk i).map id)
    (thinDenseTapes [] [] [] (thinDenseCount n)) (thinDenseTableSlots (3 : Fin 5))=_
  rw [StackIndexEmbedding.tapesAt_image,List.map_id,steinerUnaryThinZeroTableHalted_output]

private theorem thinDenseMount_start (n m : ℕ) :
    thinDenseMounted n (steinerUnaryThinZeroTableStart (n*n) (m+1) []) =
      thinDenseCfg (some thinDenseTableEntry) (thinDenseCount (n*n)) [] (thinDenseCount (m+1)) (thinDenseCount n) := by
  let frame := steinerUnaryThinZeroTableStart (n*n) (m+1) []
  let extra := thinDenseTapes [] [] [] (thinDenseCount n)
  have words : (thinDenseMounted n frame).stk=thinDenseTapes (thinDenseCount (n*n)) [] (thinDenseCount (m+1)) (thinDenseCount n) := by
    funext p
    change StackIndexEmbedding.tapesAt thinDenseTableSlots (fun i => (frame.stk i).map id) extra p=_
    simp only [List.map_id]
    by_cases used : ∃ i, thinDenseTableSlots i=p
    · obtain ⟨i,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image]
      change (steinerUnaryThinZeroTableStart (n*n) (m+1) []).stk i = _
      rw [steinerUnaryThinZeroTableStart_stk]
      fin_cases i <;> rfl
    · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i h => used ⟨i,h⟩)]
      have disjoint (i : Fin 5) : thinDenseTableSlots i≠p := fun eq => used ⟨i,eq⟩
      fin_cases p <;> first | exact (disjoint 0 rfl).elim | exact (disjoint 1 rfl).elim |
        exact (disjoint 2 rfl).elim | exact (disjoint 3 rfl).elim | exact (disjoint 4 rfl).elim | rfl
  exact congrArg (fun stk : ThinDensePorts → ThinDenseWord => (⟨some thinDenseTableEntry,thinDenseInitial,stk⟩ : ThinDenseHost.Cfg)) words

/-- Charge square construction and the actual width of all zero-load cells. -/
def steinerUnaryThinDenseZeroTime (n m : ℕ) : ℕ :=
  4*n+6+steinerUnaryProductSteps [(n,n)]+((m+1)+1+(n*n*(2*((m+1)+1)+3)+1))+1

theorem steinerUnaryThinDenseZeroTime_eq (n m : ℕ) :
    steinerUnaryThinDenseZeroTime n m=n*n*(2*m+9)+10*n+m+15 := by
  simp only [steinerUnaryThinDenseZeroTime,steinerUnaryProductSteps,steinerUnaryProductPairSteps,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  ring

/-- The table clock is cubic in any common upper bound for the two original counts. -/
theorem steinerUnaryThinDenseZeroTime_le {n m size : ℕ} (vertices : n≤size) (arcs : m≤size) :
    steinerUnaryThinDenseZeroTime n m≤2*size^3+9*size^2+11*size+15 := by
  rw [steinerUnaryThinDenseZeroTime_eq]
  calc
    n*n*(2*m+9)+10*n+m+15 ≤ size*size*(2*size+9)+10*size+size+15 := by gcongr
    _ = _ := by ring

/-- From the two original unary counts, run the native product and the exact zero-table writer. -/
noncomputable def steinerUnaryThinDenseZeroMachine_run (n m : ℕ) :
    ThinDenseRun (steinerUnaryThinDenseZeroStart n m) (steinerUnaryThinDenseZeroHalted n m) (steinerUnaryThinDenseZeroTime n m) := by
  have made := thinDensePrepare n m
  have squared := thinDenseSquare n m
  let ending := steinerUnaryThinZeroTableHalted (m+1) (steinerUnaryThinZeroTableAnswer (n*n) (m+1))
  have written := StackIndexEmbedding.mountedReturn_run thinDenseTableSlots thinDenseTableTag .finish
    (thinDenseTapes [] [] [] (thinDenseCount n)) (host := thinDenseProgram) (fun _ => rfl)
    (steinerUnaryThinZeroTableMachine_run (n*n) (m+1) [])
  rw [List.append_nil] at written
  change ThinDenseRun (thinDenseMounted n (steinerUnaryThinZeroTableStart (n*n) (m+1) [])) (thinDenseMounted n ending) _ at written
  rw [thinDenseMount_start] at written
  have stop : ThinDenseRun (thinDenseMounted n ending) (steinerUnaryThinDenseZeroHalted n m) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinDenseThen (thinDenseThen (thinDenseThen made squared) written) stop

/-- The table builder returns the reusable reversed zero cell and the saved dimension on separate tapes. -/
theorem steinerUnaryThinDenseZeroHalted_tapes (n m : ℕ) :
    let zeroCell := List.replicate (m+1) (steinerGraphSeedWordSymbol (some false))++[steinerGraphSeedWordSymbol none]
    let count := List.replicate n (steinerGraphSeedWordSymbol (some true))
    (steinerUnaryThinDenseZeroHalted n m).stk =
      ![[],zeroCell.reverse,[],steinerUnaryThinZeroTableAnswer (n*n) (m+1),[],[],count,[]] := by
  intro zeroCell count
  let table := steinerUnaryThinZeroTableHalted (m+1) (steinerUnaryThinZeroTableAnswer (n*n) (m+1))
  let extra := thinDenseTapes [] [] [] (thinDenseCount n)
  change StackIndexEmbedding.tapesAt thinDenseTableSlots (fun i => (table.stk i).map id) extra = _
  simp only [List.map_id]
  funext port
  by_cases mounted : ∃ i, thinDenseTableSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have off (i : Fin 5) : thinDenseTableSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    fin_cases port <;> try rfl
    · exact (off 1 rfl).elim
    · exact (off 3 rfl).elim

end OnlineReachabilityPreservers
