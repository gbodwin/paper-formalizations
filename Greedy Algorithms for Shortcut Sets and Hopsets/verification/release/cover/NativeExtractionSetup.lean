import SweepFlowOwners
import LogWordStep

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

def nativeFlowTapes (fields amounts arena packed : ℕ) : CoverFlowTapes :=
  ⟨fields,amounts,⟨arena,arena+packed⟩⟩

def nativeTransportLayout (arena packed rows levels : ℕ) : CoverTransportLayout :=
  let buckets := arena+packed+rows
  let owners := buckets+levels*packed
  let taken := owners+packed
  let residue := taken+levels
  ⟨buckets,owners,taken,residue,residue+levels⟩

theorem nativeTransportLayout_fits (arena packed rows levels : ℕ) :
    (nativeTransportLayout arena packed rows levels).Fits packed levels :=
  ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem nativeFlowTapes_fits {fields amounts arena packed rows levels : ℕ}
    (hFields : fields+15*rows ≤ arena) (hAmounts : amounts+rows ≤ arena) :
    (nativeFlowTapes fields amounts arena packed).Fits packed rows
      (nativeTransportLayout arena packed rows levels).buckets := by
  unfold nativeFlowTapes nativeTransportLayout
  constructor <;> dsimp only <;> omega

def nativeExtractionArgs (n k rows fields amounts arena order labels : ℕ) : List ℕ :=
  [n,k,rows,fields,amounts,arena,order,labels]

private def placeExtractionArrays : Stmt :=
  .assign 8 (.bin .add (.reg 8) (.const 1)) ;;
  .assign 9 (.bin .add (.bin .mul (.const 4) (.reg 0)) (.const 2)) ;;
  .assign 10 (.bin .add (.reg 5) (.reg 9)) ;;
  .assign 11 (.bin .add (.reg 10) (.reg 2)) ;;
  .assign 12 (.bin .add (.reg 11) (.bin .mul (.reg 8) (.reg 9))) ;;
  .assign 13 (.bin .add (.reg 12) (.reg 9)) ;;
  .assign 14 (.bin .add (.reg 13) (.reg 8)) ;;
  .assign 15 (.bin .add (.reg 14) (.reg 8))

/-- Place all fixed buffers immediately above the decoded amount region.
The directory height is derived by the existing word logarithm routine. -/
def setupNativeExtraction (logProc : ℕ) : Stmt :=
  .call 8 logProc [.reg 1] ;; placeExtractionArrays

structure NativeExtractionRegisters (st : State) (n k rows : ℕ)
    (tapes : CoverFlowTapes) (layout : CoverTransportLayout) (order labels : ℕ) : Prop where
  compact : st.regs 0 = n
  tokens : st.regs 1 = k
  rows_eq : st.regs 2 = rows
  fields : st.regs 3 = tapes.fields
  amounts : st.regs 4 = tapes.amounts
  heads : st.regs 5 = tapes.table.heads
  order_eq : st.regs 6 = order
  labels_eq : st.regs 7 = labels
  levels : st.regs 8 = k.log2+1
  packed : st.regs 9 = 4*n+2
  links : st.regs 10 = tapes.table.links
  buckets : st.regs 11 = layout.buckets
  owners : st.regs 12 = layout.owners
  taken : st.regs 13 = layout.taken
  residue : st.regs 14 = layout.residue
  trees : st.regs 15 = layout.trees

set_option maxHeartbeats 1050000 in
theorem setupNativeExtraction_runs {w n k rows fields amounts arena order labels pos logProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (hLog : host.procs[logProc]? = some log2Word)
    (hWord : 16 ≤ 2^w) (hK : k < 2^w)
    (hFit : (nativeTransportLayout arena (4*n+2) rows (k.log2+1)).trees < 2^w) :
    let tapes := nativeFlowTapes fields amounts arena (4*n+2)
    let layout := nativeTransportLayout arena (4*n+2) rows (k.log2+1)
    ∃ after, Runs w host bits (setupNativeExtraction logProc)
      (startState (nativeExtractionArgs n k rows fields amounts arena order labels) mem pos)
      .normal after (13*k.log2+56) ∧
      NativeExtractionRegisters after n k rows tapes layout order labels ∧
      after.mem = mem ∧ after.pos = pos := by
  let L := k.log2+1
  let packed := 4*n+2
  let tapes := nativeFlowTapes fields amounts arena packed
  let layout := nativeTransportLayout arena packed rows L
  let st := startState (nativeExtractionArgs n k rows fields amounts arena order labels) mem pos
  have hTwo : 2<2^w := by omega
  obtain ⟨logged,hRun,hKeep,hPos⟩ :=
    log2Word_runs (p := host) (bits := bits) (start := startState [k] mem pos) (n := k) hTwo rfl hK
  rw [← Nat.log2_eq_log_two] at hRun
  let afterLog := {logged with regs := Function.update st.regs 8 k.log2}
  have hCall : Runs w host bits (.call 8 logProc [.reg 1]) st .normal afterLog (13*k.log2+12) :=
    runs_call_iff.mpr ⟨[k],_,.returned k.log2,logged,13*k.log2+10,rfl,hLog,hRun,rfl,rfl,by simp [argsSize,Expr.size]; omega⟩
  have hOne : 1<2^w := by omega
  have hFour : 4<2^w := by omega
  have hLayout : layout.trees < 2^w := hFit
  have hLevel : L < 2^w := by
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  have hProducts : L*packed < 2^w ∧ 4*n < 2^w ∧ 4*n+2 < 2^w := by
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    have hp : packed = 4*n+2 := rfl
    exact ⟨by omega,by omega,by omega⟩
  have hLinks : tapes.table.links < 2^w := by
    change arena+packed < 2^w
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  have hBuckets : layout.buckets < 2^w := by
    change arena+packed+rows < 2^w
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  have hOwners : layout.owners < 2^w := by
    change arena+packed+rows+L*packed < 2^w
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  have hTaken : layout.taken < 2^w := by
    change arena+packed+rows+L*packed+packed < 2^w
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  have hResidue : layout.residue < 2^w := by
    change arena+packed+rows+L*packed+packed+L < 2^w
    change arena+packed+rows+L*packed+packed+L+L < 2^w at hLayout
    omega
  let r := Function.update (Function.update (Function.update afterLog.regs 8 L) 9 packed) 10 tapes.table.links
  let t := Function.update (Function.update (Function.update r 11 layout.buckets) 12 layout.owners) 13 layout.taken
  let after := {afterLog with regs := Function.update (Function.update t 14 layout.residue) 15 layout.trees}
  have hPlace : Runs w host bits placeExtractionArrays afterLog .normal after 43 := by
    have hLow : arena+(4*n+2) < 2^w := hLinks
    have hA : arena+(4*n+2)+rows < 2^w := hBuckets
    have hB : arena+(4*n+2)+rows+L*(4*n+2) < 2^w := hOwners
    have hC : arena+(4*n+2)+rows+L*(4*n+2)+(4*n+2) < 2^w := hTaken
    have hD : arena+(4*n+2)+rows+L*(4*n+2)+(4*n+2)+L < 2^w := hResidue
    have hE : arena+(4*n+2)+rows+L*(4*n+2)+(4*n+2)+L+L < 2^w := hLayout
    have hP : L*(4*n+2) < 2^w := hProducts.1
    exact ⟨8,by simp [placeExtractionArrays,exec,Expr.eval,Expr.size,BinOp.eval,
      after,t,r,afterLog,st,nativeExtractionArgs,startState,hOne,hTwo,hFour,
      show k.log2+1<2^w from hLevel,hProducts.2.1,hProducts.2.2,hLow,hA,hB,hC,hD,hE,hP,
      layout,tapes,nativeTransportLayout,nativeFlowTapes,packed,L]⟩
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨afterLog,13*k.log2+12,43,hCall,hPlace,by omega⟩),?_,hKeep,hPos⟩
  constructor <;> simp [after,t,r,afterLog,st,nativeExtractionArgs,startState,tapes,nativeFlowTapes] <;> rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
