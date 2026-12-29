import WordFieldBits
import MinCostFlow.Statement.Problem

/-! Calculate the pinned solver's exact limb-width header in the host.
The input is a prepared contiguous buffer of the field magnitudes. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM MinCostFlow

private def edgeMagnitudes (e : Edge) : List ℕ :=
  [e.tail,e.head,e.lower.natAbs,e.upper.natAbs,e.cost.natAbs]

/-- Word values whose signed bit counts determine the solver header. -/
def inputMagnitudes (I : Instance) : List ℕ :=
  I.n :: I.m :: (I.edges.flatMap edgeMagnitudes ++ I.demand.map Int.natAbs)

private theorem fieldBits_append (a b : List ℕ) : fieldBits (a++b) = fieldBits a+fieldBits b := by
  simp [fieldBits,List.sum_append]

private theorem edgeMagnitudes_bits (e : Edge) : fieldBits (edgeMagnitudes e) = e.bits := by
  simp [fieldBits,edgeMagnitudes,Edge.bits,intBits,Nat.add_assoc]

/-- The actual field scan sums the same signed bit lengths as the
external encoder, including both dimensions and the lower capacities. -/
theorem inputMagnitudes_bits (I : Instance) : fieldBits (inputMagnitudes I) = I.bitLength := by
  have hEdges (edges : List Edge) :
      fieldBits (edges.flatMap edgeMagnitudes) = (edges.map Edge.bits).sum := by
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons,fieldBits_append,edgeMagnitudes_bits,ih,List.map_cons,List.sum_cons]
  have hDemand : fieldBits (I.demand.map Int.natAbs) = (I.demand.map intBits).sum := by
    simp only [fieldBits,List.map_map]
    rfl
  change intBits (I.n : ℤ)+ (intBits (I.m : ℤ)+
    fieldBits (I.edges.flatMap edgeMagnitudes ++ I.demand.map Int.natAbs)) = I.bitLength
  rw [fieldBits_append,hEdges,hDemand]
  simp [Instance.bitLength,Nat.add_assoc]

theorem inputMagnitudes_length (I : Instance) :
    (inputMagnitudes I).length = 2+5*I.edges.length+I.demand.length := by
  have hEdges (edges : List Edge) : (edges.flatMap edgeMagnitudes).length = 5*edges.length := by
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,edgeMagnitudes,ih]
      omega
  simp only [inputMagnitudes,List.length_cons,List.length_append,List.length_map,hEdges]
  omega

/-- Call the magnitude scan, take its logarithm, and return the actual
encoded limb width. The two input registers are unchanged by the calls. -/
def requestWidthBody (scanProc logProc : ℕ) : Stmt :=
  .seq (.call 2 scanProc [.reg 0,.reg 1])
    (.seq (.call 3 logProc [.reg 2]) (.ret (.bin .add (.reg 3) (.const 1))))

/-- Compute the exact width with one initial scan and one logarithm.
The count includes all calls and leaves the magnitude buffer intact. -/
theorem requestWidthBody_runs {w scanProc logProc src : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (I : Instance)
    (hScan : host.procs[scanProc]? = some (sumFieldBitsBody logProc))
    (hLog : host.procs[logProc]? = some log2Word) (hTwo : 2 < 2^w)
    (hSrc : st.regs 0 = src) (hNum : st.regs 1 = (inputMagnitudes I).length)
    (hData : ListAt st.mem src (inputMagnitudes I))
    (hWord : ∀ x ∈ inputMagnitudes I, x < 2^w)
    (hBuffer : src+(inputMagnitudes I).length < 2^w) (hBitLength : I.bitLength < 2^w) :
    ∃ finish, Runs w host bits (requestWidthBody scanProc logProc) st (.returned I.limbWidth) finish
        (fieldScanCost (inputMagnitudes I)+13*Nat.log 2 I.bitLength+29) ∧
      finish.mem = st.mem ∧ finish.pos = st.pos := by
  let xs := inputMagnitudes I
  let scanStart := startState [src,xs.length] st.mem st.pos
  have hBits : fieldBits xs < 2^w := (inputMagnitudes_bits I).symm ▸ hBitLength
  obtain ⟨scanned,hScanned,hScanMem,hScanPos⟩ := sumFieldBitsBody_runs hLog hTwo xs
    (st := scanStart) (src := src) (by simp [scanStart,startState]) (by simp [scanStart,startState])
    hData hWord hBuffer hBits
  have hBitsEq : fieldBits xs = I.bitLength := inputMagnitudes_bits I
  rw [hBitsEq] at hScanned
  let afterScan := {scanned with regs := Function.update st.regs 2 I.bitLength}
  have hScanCall : Runs w host bits (.call 2 scanProc [.reg 0,.reg 1]) st .normal afterScan
      (fieldScanCost xs+11) := by
    refine runs_call_iff.mpr ⟨[src,xs.length],sumFieldBitsBody logProc,.returned I.bitLength,scanned,
      _,by simp [xs,evalArgs,Expr.eval,hSrc,hNum],hScan,hScanned,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  let logStart := startState [I.bitLength] afterScan.mem afterScan.pos
  obtain ⟨logged,hLogged,hLogMem,hLogPos⟩ := log2Word_runs (p := host) (bits := bits) (start := logStart)
    hTwo (by simp [logStart,startState]) hBitLength
  let finish := {logged with regs := Function.update afterScan.regs 3 (Nat.log 2 I.bitLength)}
  have hLogCall : Runs w host bits (.call 3 logProc [.reg 2]) afterScan .normal finish
      (13*Nat.log 2 I.bitLength+12) := by
    refine runs_call_iff.mpr ⟨[I.bitLength],log2Word,.returned (Nat.log 2 I.bitLength),logged,
      _,by simp [afterScan,evalArgs,Expr.eval],hLog,hLogged,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  have hWidth : Nat.log 2 I.bitLength+1 < 2^w := by
    by_cases hz : I.bitLength = 0
    · simp only [hz,Nat.log_zero_right,Nat.zero_add]
      exact (by decide : 1 < 2).trans hTwo
    · have h := Nat.log_lt_self 2 hz
      omega
  have hRet : Runs w host bits (.ret (.bin .add (.reg 3) (.const 1))) finish (.returned I.limbWidth)
      finish 4 :=
    runs_ret_iff.mpr ⟨I.limbWidth,by
      simp [finish,Expr.eval,BinOp.eval,show 1 < 2^w by omega,hWidth,Instance.limbWidth],rfl,rfl,rfl⟩
  have hSuffix : Runs w host bits (.seq (.call 3 logProc [.reg 2]) (.ret (.bin .add (.reg 3) (.const 1))))
      afterScan (.returned I.limbWidth) finish (13*Nat.log 2 I.bitLength+17) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hLogCall,hRet,by omega⟩)
  have hAll : Runs w host bits (requestWidthBody scanProc logProc) st (.returned I.limbWidth)
      finish (fieldScanCost xs+13*Nat.log 2 I.bitLength+29) :=
    runs_seq_iff.mpr (Or.inr ⟨afterScan,_,_,hScanCall,hSuffix,by omega⟩)
  exact ⟨finish,hAll,hLogMem.trans hScanMem,hLogPos.trans hScanPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
