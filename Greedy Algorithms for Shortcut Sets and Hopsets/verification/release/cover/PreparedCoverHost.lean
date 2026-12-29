import AuxiliaryFromResidual
import CoverEncodeSpace
import GreedyShortcuts.ChainCoverPackedSolver

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput FlowPriceTransport

/-- The encoder, solver runner, decoder, and request builders placed in
one WordRAM program. Each call below uses the procedure at its named index. -/
structure PreparedCoverLayout (solver : WordRAMCostedSolver) (host : Program) where
  encodeProc : ℕ
  solveProc : ℕ
  roundProc : ℕ
  widthProc : ℕ
  fieldsProc : ℕ
  scanProc : ℕ
  logProc : ℕ
  inputFieldProc : ℕ
  intProc : ℕ
  runnerProc : ℕ
  decodeLoopProc : ℕ
  decodeWordProc : ℕ
  residualLoopProc : ℕ
  residualRowProc : ℕ
  residualArcProc : ℕ
  builderProc : ℕ
  headerProc : ℕ
  startLoopProc : ℕ
  auxLoopProc : ℕ
  supplyProc : ℕ
  headerBlockProc : ℕ
  startRowProc : ℕ
  auxRowProc : ℕ
  arcProc : ℕ
  arcBlockProc : ℕ
  writeFieldProc : ℕ
  encodeAt : host.procs[encodeProc]? = some (encodePackedRequest widthProc fieldsProc)
  solveAt : host.procs[solveProc]? = some (solveDecodeBody runnerProc decodeLoopProc)
  roundAt : host.procs[roundProc]? = some (encodeSolveBody encodeProc solveProc)
  widthAt : host.procs[widthProc]? = some (requestWidthBody scanProc logProc)
  fieldsAt : host.procs[fieldsProc]? = some (encodePackedFieldsBody inputFieldProc)
  scanAt : host.procs[scanProc]? = some (sumFieldBitsBody logProc)
  logAt : host.procs[logProc]? = some log2Word
  inputFieldAt : host.procs[inputFieldProc]? = some (encodePackedField intProc)
  intAt : host.procs[intProc]? = some encodeIntWord
  runnerAt : host.HasAt runnerProc (runner solver.program solver.wordConstant runnerProc)
  decodeLoopAt : host.procs[decodeLoopProc]? = some (decodeAmountsLoop decodeWordProc)
  decodeWordAt : host.procs[decodeWordProc]? = some decodeAmount
  residualLoopAt : host.procs[residualLoopProc]? = some (emitResidualRows residualRowProc)
  residualRowAt : host.procs[residualRowProc]? = some (emitResidualRow residualArcProc)
  residualArcAt : host.procs[residualArcProc]? = some emitResidualArc
  builderAt : host.procs[builderProc]? = some (buildAuxiliaryTapes headerProc startLoopProc auxLoopProc supplyProc)
  headerAt : host.procs[headerProc]? = some (writeRequestHeader headerBlockProc)
  startLoopAt : host.procs[startLoopProc]? = some (writeAuxiliaryRows startRowProc 1)
  auxLoopAt : host.procs[auxLoopProc]? = some (writeAuxiliaryRows auxRowProc 4)
  supplyAt : host.procs[supplyProc]? = some (writeAuxiliarySupply writeFieldProc)
  headerBlockAt : host.procs[headerBlockProc]? = some (writeRequestBlock writeFieldProc 2)
  startRowAt : host.procs[startRowProc]? = some (writeAuxiliaryStartRow arcProc)
  auxRowAt : host.procs[auxRowProc]? = some (writeAuxiliaryResidualRow arcProc)
  arcAt : host.procs[arcProc]? = some (writeRequestArc arcBlockProc)
  arcBlockAt : host.procs[arcBlockProc]? = some (writeRequestBlock writeFieldProc 5)
  writeFieldAt : host.procs[writeFieldProc]? = some writeRequestField

private def secondArgs : List Expr := [.reg 6,.reg 10,.reg 9,.reg 11]

/-- The second solver call is built from the first literal decoded reply. -/
def PreparedCoverLayout.body {solver : WordRAMCostedSolver} {host : Program}
    (layout : PreparedCoverLayout solver host) : Stmt :=
  .seq (encodeSolvePrefix layout.encodeProc layout.solveProc)
    (.seq (residualFromHostReply layout.residualLoopProc)
      (.seq (auxiliaryFromResidual layout.builderProc)
        (.seq (.call 13 layout.roundProc secondArgs) (.ret (.reg 13)))))

/-- Upper bound for one encoded, linked and decoded solver call. -/
def preparedCallBound (solver : WordRAMCostedSolver) {n : ℕ} (q : Request n) : ℕ :=
  let input := q.externalInstance.encode
  let width := wordSize solver.wordConstant input
  let M := q.arcs.length+1
  runnerScale solver.program*((solver.solve q).2+input.length+width+1)+
    36*q.arcs.length+95+6*M*(26*Nat.log 2 M+111)

private theorem prepared_price_feasible {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (first : List ℕ) (hOpt : (preparedSplitRequest p ell).ReturnedOptimum first) :
    ∃ amounts : (preparedPriceRequest p ell first).Amounts,
      (preparedPriceRequest p ell first).RowsFeasible amounts := by
  obtain ⟨f,_,hFirstFormat⟩ := splitRequest_returned_optimum hp ell first hOpt
  let rs := residualArcs (min ell p.labels.size) p.edges first
  have hEdge (u v : Fin p.labels.size) : (u,v) ∈ p.edges ↔ u ≠ v ∧ p.graph u v :=
    ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩,And.right⟩
  have hNodup : (rs.map fun a => (a.tail,a.head)).Nodup := by
    dsimp only [rs]
    rw [hFirstFormat]
    exact residualArcs_endpoints_nodup (Prepared.acyclic hp) f p.edges hp.nodup hEdge
  let direct : FlowPriceTransport.Flow (AuxiliaryModel.edge rs) := {
    amount := fun _ _ => 0
    start := fun _ => 1
    allowed := fun _ _ h => (Nat.not_lt_zero _ h).elim
    amount_le := fun _ _ => Nat.zero_le _
    start_le := fun v => by rw [Fintype.card_fin]; have := v.isLt; omega
    balance := fun _ => by simp }
  have hInjective := AuxiliaryModel.endpoints_injective rs hNodup
  exact ⟨_,(AuxiliaryModel.request rs).rowsFeasible_of_matrix hInjective
    (AuxiliaryModel.matrixOfFlow_feasible hInjective direct)⟩

private theorem residual_count_bound (p : Prepared) (ell : ℕ) (first : List ℕ) :
    (residualArcs (min ell p.labels.size) p.edges first).length ≤ 2*(preparedSplitRequest p ell).arcs.length := by
  simpa only [preparedSplitRequest,List.length_map] using residualArcs_length (min ell p.labels.size) p.edges first

private theorem encodeLength_le {n : ℕ} (q : Request n) (hDim : n ≤ q.arcs.length+1)
    (hData : q.DataBound (q.arcs.length+1) 1) : q.externalInstance.encode.length ≤ 13*(q.arcs.length+1) := by
  have h := q.externalInput_words hData
  omega

/-- Both linked calls run in one host. The second request is emitted
from the actual decoded first answer, and both decoded answers survive. -/
theorem PreparedCoverLayout.runs {solver : WordRAMCostedSolver} {host : Program}
    (layout : PreparedCoverLayout solver host) {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (ell b : ℕ) {mags tape dest pos : ℕ} {mem : ℕ → ℕ}
    (hMags : ListAt mem mags (inputMagnitudes (preparedSplitRequest p ell).externalInstance))
    (hTape : ListAt mem tape (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hMagsBelow : mags+(inputMagnitudes (preparedSplitRequest p ell).externalInstance).length ≤ dest)
    (hTapeBelow : tape+3*(requestFields (preparedSplitRequest p ell).externalInstance).length ≤ dest)
    (hZero : ZeroFrom mem dest) (hDest : dest ≤ 2^b)
    (hDataSpace : 216*((preparedSplitRequest p ell).arcs.length+1)^2 < 2^b)
    (hSolverSpace : solver.wordConstant*(2*Nat.log 2 (3*((preparedSplitRequest p ell).arcs.length+1))+8) ≤ b) :
    let q := preparedSplitRequest p ell
    let I := q.externalInstance
    ∃ (first second : List ℕ) (finish : State) (next firstDecoded secondDecoded cost : ℕ),
      (solver.solve q).1 = some first ∧ q.ReturnedOptimum first ∧
      (solver.solve (preparedPriceRequest p ell first)).1 = some second ∧
      (preparedPriceRequest p ell first).ReturnedOptimum second ∧
      Runs (b+3) host (fun _ => false) layout.body
        (startState [mags,tape,(requestFields I).length,dest] mem pos) (.returned next) finish cost ∧
      ListAt finish.mem firstDecoded first ∧ ListAt finish.mem secondDecoded second ∧
      firstDecoded+first.length ≤ secondDecoded ∧ ZeroFrom finish.mem next ∧
      (∀ i < dest, finish.mem i = mem i) ∧
      cost ≤ preparedCallBound solver q + preparedCallBound solver (preparedPriceRequest p ell first)
        +812*q.arcs.length+488 := by
  let q := preparedSplitRequest p ell
  let I := q.externalInstance
  let N := 4*p.labels.size+2
  let M := q.arcs.length+1
  let w := b+3
  let width₁ := wordSize solver.wordConstant I.encode
  let heap₁ := dest+I.encode.length
  let fresh := heap₁+1+2^width₁
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMsq : M ≤ M^2 := by
    simpa only [Nat.mul_one,pow_two] using Nat.mul_le_mul_left M hM
  have hWhole : 2^b ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)
  have hPositive : 0 < (2:ℕ)^b := Nat.two_pow_pos _
  obtain ⟨hDim,hData⟩ := splitRequest_dataBound_rows p ell
  change N ≤ M at hDim
  change 216*M^2 < 2^b at hDataSpace
  change solver.wordConstant*(2*Nat.log 2 (3*M)+8) ≤ b at hSolverSpace
  have hBoundWidth {d : ℕ} (request : Request d) (hDimension : d ≤ request.arcs.length+1)
      (hMagnitude : request.DataBound (request.arcs.length+1) 1) (hMax : request.arcs.length+1 ≤ 3*M) :
      wordSize solver.wordConstant request.externalInstance.encode ≤ b := by
    have hlog := Nat.log_mono_right (b := 2) hMax
    exact (packed_guestWidth_le request solver hDimension hMagnitude).trans
      ((Nat.mul_le_mul_left _ (by omega)).trans hSolverSpace)
  have hWidth₁ : width₁ ≤ b := hBoundWidth q hDim hData (by omega)
  have hLen₁ : I.encode.length < 2^b := (encodeLength_le q hDim hData).trans_lt (by omega)
  have hRoom₁ : heap₁+2^(width₁+1)+2 ≤ 2^w :=
    (successive_encoded_guest_buffers (len₂ := 0) (gap := 0) (w₂ := 0)
      hDest hLen₁ hPositive hPositive.le hWidth₁ (Nat.zero_le _)).1
  have hWord₁ : 18*M^2 < 2^w := (by omega : 18*M^2 < 2^b).trans_le hWhole
  have hFirstFeasible := splitRequest_has_feasible_rows hp ell
  obtain ⟨first,out₁,done₁,cost₁,hReply₁,hOpt₁,_,_,hKeep₁,hInput₁,hTag₁,_,hValues₁,hFresh₁,
    hAmounts₁,hFreshFits,hRun₁,hR1,hR3,hR4,hR5,hCost₁⟩ :=
    solver.encodeSolveHost_runs q hDim hData hFirstFeasible (w := w) (pos := pos)
      layout.encodeAt layout.solveAt layout.widthAt layout.fieldsAt layout.scanAt layout.logAt
      layout.inputFieldAt layout.intAt layout.runnerAt layout.decodeLoopAt layout.decodeWordAt
      hMags hTape hMagsBelow hTapeBelow hZero hWord₁ hRoom₁
  let rs := residualArcs (min ell p.labels.size) p.edges first
  let r := rs.length
  let F := 3+6*N+5*r
  let scratch := 4*r+4*F
  let mags₂ := fresh+4*r
  let tape₂ := mags₂+F
  let dest₂ := mags₂+4*F
  let q₂ := preparedPriceRequest p ell first
  let I₂ := q₂.externalInstance
  let width₂ := wordSize solver.wordConstant I₂.encode
  let heap₂ := dest₂+I₂.encode.length
  let fresh₂ := heap₂+1+2^width₂
  let f₁ := heap₁+1+out₁.length
  have hr : r ≤ 2*q.arcs.length := residual_count_bound p ell first
  have hRows₂ : q₂.arcs.length+1 ≤ 3*M := by
    have h := preparedPriceRequest_length_le p ell first
    change q₂.arcs.length ≤ N+2*q.arcs.length at h
    have hN : N ≤ q.arcs.length+1 := hDim
    change q₂.arcs.length+1 ≤ 3*(q.arcs.length+1)
    omega
  obtain ⟨hDim₂,hData₂⟩ := priceRequest_dataBound_rows p ell first
  have hLen₂ : I₂.encode.length < 2^b :=
    (encodeLength_le q₂ hDim₂ hData₂).trans_lt (by omega)
  have hWidth₂ : width₂ ≤ b := hBoundWidth q₂ hDim₂ hData₂ hRows₂
  have hScratch : scratch ≤ 2^b := by
    have hSmall : scratch ≤ 72*M := by dsimp [scratch,F,M] at *; omega
    omega
  have hRoom₂ : heap₂+2^(width₂+1)+2 ≤ 2^w := by
    have h := (successive_encoded_guest_buffers hDest hLen₁ hLen₂ hScratch hWidth₁ hWidth₂).2
    change _ ≤ 2^w at h
    dsimp only [heap₂,dest₂,mags₂,fresh,heap₁,scratch]
    omega
  have hFit₂ : dest₂ < 2^w := by
    have hPow := Nat.two_pow_pos (width₂+1)
    change dest₂+I₂.encode.length+2^(width₂+1)+2 ≤ 2^w at hRoom₂
    omega
  have hRestFit : fresh+4*r < 2^w := by dsimp [dest₂,mags₂] at hFit₂; omega
  have hWord₂ : 18*(q₂.arcs.length+1)^2 < 2^w := by
    have hS := Nat.pow_le_pow_left hRows₂ 2
    have hB : 18*(3*M)^2 ≤ 216*M^2 := by ring_nf; omega
    exact (((Nat.mul_le_mul_left 18 hS).trans hB).trans_lt hDataSpace).trans_le hWhole
  have hFields₁ : (requestFields I).length = 2+5*q.arcs.length+N := by
    rw [requestFields_length,inputMagnitudes_length]
    have hRows : I.edges.length = q.arcs.length := q.externalInstance_rows
    have hDemand : I.demand.length = N := q.externalInstance_valid.2
    rw [hRows,hDemand]
  have hDestBelow : dest ≤ fresh :=
    (Nat.le_add_right dest I.encode.length).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hOldTape : tape+3*(requestFields I).length ≤ dest := hTapeBelow
  have hTapeBelow₁ : tape+6+15*q.arcs.length ≤ fresh := by
    apply Nat.le_trans _ hDestBelow
    rw [hFields₁] at hOldTape
    omega
  have hNarrow : N ≤ mags₂ := by
    apply Nat.le_trans _ (hDestBelow.trans (Nat.le_add_right fresh (4*r)))
    rw [hFields₁] at hOldTape
    omega
  have hKeepTape : ListAt done₁.mem tape (fieldsInput (requestFields I)) := by
    intro i hi
    have hIdx := hi
    rw [fieldsInput_length] at hIdx
    exact (hKeep₁ (tape+i) ((Nat.add_lt_add_left hIdx tape).trans_le hOldTape)).trans (hTape i hi)
  obtain ⟨afterResidual,resCost,hRunR,hResidual,hKeepR,hRegs,_,hCostR⟩ :=
    residualFromHostReply_runs p ell first out₁ (w := w) (bits := fun _ => false)
      (st := done₁) (tape := tape) (dest := dest) (next := fresh)
      layout.residualLoopAt layout.residualRowAt layout.residualArcAt hKeepTape hInput₁ hTag₁ hValues₁ hOpt₁
      hR1 hR3 hR4 hR5 hTapeBelow₁ hAmounts₁ hRestFit
  have hFirstBelow : dest+1 < fresh := by
    have hHead : 2 < I.encode.length := by simp [MinCostFlow.Instance.encode]
    exact (Nat.add_lt_add_left (by omega : 1 < I.encode.length) dest).trans_le
      ((Nat.le_add_right heap₁ 1).trans (Nat.le_add_right _ _))
  have hVertexWord : afterResidual.mem (dest+1) = N := by
    have h : done₁.mem (dest+1) = I.n := by
      simpa [MinCostFlow.Instance.encode] using hInput₁ 1 (by simp [MinCostFlow.Instance.encode])
    exact (hKeepR (dest+1) (Or.inl hFirstBelow)).trans h
  have hConst : 15 < 2^w := by omega
  have hA3 : afterResidual.regs 3 = dest := by simp [hRegs,hR3]
  have hA5 : afterResidual.regs 5 = fresh := by
    have hR : done₁.regs 5 = fresh := hR5
    simpa only [hRegs,Function.update_of_ne (by decide : 5 ≠ 6)] using hR
  have hA6 : afterResidual.regs 6 = mags₂ := by
    rw [hRegs,Function.update_self]
  obtain ⟨prepared,prepCost,hRunP,hTapes,h6,h9,h10,h11,_,hCostP⟩ :=
    auxiliaryFromResidual_runs (w := w) (bits := fun _ => false) (firstDest := dest) (src := fresh)
      rs layout.builderAt layout.headerAt layout.headerBlockAt layout.startLoopAt layout.startRowAt
      layout.auxLoopAt layout.auxRowAt layout.arcAt layout.arcBlockAt layout.supplyAt layout.writeFieldAt
      hA3 hA5 hA6 hVertexWord (hFirstBelow.trans hFreshFits) hResidual hNarrow hConst hFit₂
  have hFields₂ : (requestFields I₂).length = F := auxiliary_request_fields_length rs
  change RequestTapeWrites afterResidual.mem prepared.mem tape₂ mags₂ (requestFields I₂) at hTapes
  have hZero₂ : ZeroFrom prepared.mem dest₂ := by
    intro i hi
    have ht : tape₂+3*(requestFields I₂).length ≤ i := by rw [hFields₂]; dsimp [tape₂,dest₂] at *; omega
    have hm : mags₂+(requestFields I₂).length ≤ i := by rw [hFields₂]; dsimp [dest₂] at hi; omega
    have hOutside : mags₂ ≤ i := by dsimp [dest₂] at hi; omega
    exact (hTapes.frame i (Or.inr ht) (Or.inr hm)).trans
      ((hKeepR i (Or.inr hOutside)).trans (hFresh₁ i ((Nat.le_add_right fresh (4*r)).trans hOutside)))
  have hMags₂ : ListAt prepared.mem mags₂ (inputMagnitudes I₂) := by
    rw [← requestFields_magnitudes]
    exact hTapes.magnitudes
  obtain ⟨second,out₂,done₂,cost₂,hReply₂,hOpt₂,_,hRun₂,hKeep₂,_,_,_,hValues₂,hFresh₂,_,_,_,_,_,_,_,hCost₂⟩ :=
    solver.encodeSolveHost_runs q₂ hDim₂ hData₂ (prepared_price_feasible hp ell first hOpt₁)
      (w := w) (pos := prepared.pos) (mags := mags₂) (tape := tape₂) (dest := dest₂)
      layout.encodeAt layout.solveAt layout.widthAt layout.fieldsAt layout.scanAt layout.logAt
      layout.inputFieldAt layout.intAt layout.runnerAt layout.decodeLoopAt layout.decodeWordAt
      hMags₂ hTapes.words (by rw [← requestFields_length,hFields₂]; dsimp [dest₂]; omega)
      (by rw [hFields₂]; dsimp [tape₂,dest₂]; omega) hZero₂ hWord₂ hRoom₂
  let finish := {done₂ with regs := Function.update prepared.regs 13 fresh₂}
  have hCall₂ : Runs w host (fun _ => false) (.call 13 layout.roundProc secondArgs)
      prepared .normal finish (cost₂+5) := by
    refine runs_call_iff.mpr ⟨[mags₂,tape₂,(requestFields I₂).length,dest₂],_,.returned fresh₂,done₂,cost₂,
      ?_,layout.roundAt,hRun₂,rfl,rfl,?_⟩
    · simp [secondArgs,evalArgs,Expr.eval,h6,h9,h10,h11,hFields₂,tape₂,mags₂,dest₂,F,N,r]
    · simp [secondArgs,argsSize,Expr.size]
      omega
  have hRet : Runs w host (fun _ => false) (.ret (.reg 13)) finish (.returned fresh₂) finish 2 :=
    runs_ret_iff.mpr ⟨_,by simp [finish,Expr.eval],rfl,rfl,rfl⟩
  have hTail : Runs w host (fun _ => false) (.seq (.call 13 layout.roundProc secondArgs) (.ret (.reg 13)))
      prepared (.returned fresh₂) finish (cost₂+8) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,cost₂+5,2,hCall₂,hRet,by omega⟩)
  have hPrepTail : Runs w host (fun _ => false)
      (.seq (auxiliaryFromResidual layout.builderProc) (.seq (.call 13 layout.roundProc secondArgs) (.ret (.reg 13))))
      afterResidual (.returned fresh₂) finish (prepCost+cost₂+9) :=
    runs_seq_iff.mpr (Or.inr ⟨prepared,prepCost,cost₂+8,hRunP,hTail,by omega⟩)
  have hResTail : Runs w host (fun _ => false) (.seq (residualFromHostReply layout.residualLoopProc)
      (.seq (auxiliaryFromResidual layout.builderProc) (.seq (.call 13 layout.roundProc secondArgs) (.ret (.reg 13)))))
      done₁ (.returned fresh₂) finish (resCost+prepCost+cost₂+10) :=
    runs_seq_iff.mpr (Or.inr ⟨afterResidual,resCost,prepCost+cost₂+9,hRunR,hPrepTail,by omega⟩)
  let cost := cost₁-3+resCost+prepCost+cost₂+11
  let f₂ := heap₂+1+out₂.length
  have hFrame (i : ℕ) (hi : i < fresh) : finish.mem i = done₁.mem i := by
    have hMags₂ : fresh ≤ mags₂ := by dsimp [mags₂]; omega
    have hTape₂ : mags₂ ≤ tape₂ := Nat.le_add_right _ _
    have hDest₂ : mags₂ ≤ dest₂ := Nat.le_add_right _ _
    have hLow := hi.trans_le hMags₂
    exact (hKeep₂ i (hLow.trans_le hDest₂)).trans
      ((hTapes.frame i (Or.inl (hLow.trans_le hTape₂)) (Or.inl hLow)).trans (hKeepR i (Or.inl hi)))
  refine ⟨first,second,finish,fresh₂,f₁,f₂,cost,hReply₁,hOpt₁,hReply₂,hOpt₂,?_,?_,hValues₂,?_,hFresh₂,?_,?_⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨done₁,cost₁-3,resCost+prepCost+cost₂+10,hRun₁,hResTail,by dsimp [cost]; omega⟩)
  · intro i hi
    exact (hFrame (f₁+i) (by change f₁+first.length < fresh at hAmounts₁; omega)).trans (hValues₁ i hi)
  · change f₁+first.length < fresh at hAmounts₁
    dsimp [f₂,heap₂,dest₂,mags₂]
    omega
  · intro i hi
    exact (hFrame i (hi.trans_le hDestBelow)).trans (hKeep₁ i hi)
  · have h₁ : cost₁ ≤ preparedCallBound solver q := hCost₁
    have h₂ : cost₂ ≤ preparedCallBound solver q₂ := hCost₂
    change resCost ≤ 135*q.arcs.length+24 at hCostR
    change prepCost ≤ 247*N+215*r+206 at hCostP
    have hN : N ≤ q.arcs.length+1 := hDim
    change cost ≤ preparedCallBound solver q+preparedCallBound solver q₂+812*q.arcs.length+488
    dsimp [cost]
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
