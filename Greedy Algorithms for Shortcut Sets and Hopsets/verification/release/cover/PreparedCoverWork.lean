import AssemblePreparedCoverHost
import ExternalWorkBound

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def callEnvelope (solver : WordRAMCostedSolver) (W : ℕ → ℕ) (m : ℕ) : ℕ :=
  runnerScale solver.program * (W m+(14+10*solver.wordConstant)*(m+1)) +
    131*(m+1)+822*(m+1)*(1+Nat.log2 (2*m+1))

private theorem callEnvelope_mono (solver : WordRAMCostedSolver) {W : ℕ → ℕ}
    (hW : Monotone W) : Monotone (callEnvelope solver W) := by
  intro m r h
  unfold callEnvelope
  have hLog : Nat.log2 (2*m+1) ≤ Nat.log2 (2*r+1) := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (hW h) (Nat.mul_le_mul_left _ (by omega))))
    (Nat.mul_le_mul_left _ (by omega)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

private theorem preparedCallBound_le {n : ℕ} (q : Request n) (solver : WordRAMCostedSolver)
    (W : ℕ → ℕ) (hSolve : (solver.solve q).2 ≤ W q.arcs.length)
    (hDim : n ≤ q.arcs.length+1) (hData : q.DataBound (q.arcs.length+1) 1) :
    preparedCallBound solver q ≤ callEnvelope solver W q.arcs.length := by
  let m := q.arcs.length
  let M := m+1
  have hIn : q.externalInstance.encode.length ≤ 13*M := by
    have h := q.externalInput_words hData
    change n ≤ M at hDim
    change q.externalInstance.encode.length ≤ 3+10*m+3*n at h
    omega
  have hL : Nat.log 2 M ≤ M := Nat.log_le_self 2 M
  have hWidth := packed_guestWidth_le q solver hDim hData
  have hWidth' : wordSize solver.wordConstant q.externalInstance.encode ≤ 10*solver.wordConstant*M := by
    have hLinear : 2*Nat.log 2 M+8 ≤ 10*M := by
      have hPos : 1 ≤ M := Nat.succ_pos _
      omega
    have h := Nat.mul_le_mul_left solver.wordConstant hLinear
    rw [← Nat.mul_assoc,Nat.mul_comm solver.wordConstant 10] at h
    exact hWidth.trans h
  have hInput : (solver.solve q).2+q.externalInstance.encode.length+
      wordSize solver.wordConstant q.externalInstance.encode+1 ≤ W m+(14+10*solver.wordConstant)*M := by
    rw [Nat.add_mul]
    have hPos : 1 ≤ M := Nat.succ_pos _
    change (solver.solve q).2 ≤ W m at hSolve
    omega
  have hLog : Nat.log 2 M ≤ Nat.log2 (2*m+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by dsimp [M]; omega)
  have hEnc : 6*M*(26*Nat.log 2 M+111) ≤ 822*M*(1+Nat.log2 (2*m+1)) := by
    have hOne : 26*Nat.log 2 M+111 ≤ 137*(1+Nat.log2 (2*m+1)) := by omega
    calc
      _ ≤ 6*M*(137*(1+Nat.log2 (2*m+1))) := Nat.mul_le_mul_left _ hOne
      _ = _ := by ring
  change _ ≤ runnerScale solver.program*(W m+(14+10*solver.wordConstant)*M)+131*M+
    822*M*(1+Nat.log2 (2*m+1))
  have hDec : 36*m+95 ≤ 131*M := by dsimp [M]; omega
  dsimp only [preparedCallBound]
  rw [Nat.add_assoc (runnerScale solver.program * _) (36*q.arcs.length) 95]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hInput) hDec) hEnc)

private def coverEnvelope (solver : WordRAMCostedSolver) (W : ℕ → ℕ) (R : ℕ) : ℕ :=
  2*callEnvelope solver W (34*R+4)+812*(13*R+1)+488

private theorem coverEnvelope_almostLinear (solver : WordRAMCostedSolver) {W : ℕ → ℕ}
    (hW : AlmostLinearWork W) : AlmostLinearWork (coverEnvelope solver W) := by
  apply almostLinearWork_of_log_factor
  intro ε hε
  obtain ⟨B,hB,hBound⟩ := hW ε hε
  let c := runnerScale solver.program
  let a : ℕ := c*(14+10*solver.wordConstant)+131+822*8
  refine ⟨2*((c : ℝ)*B*39^(1+ε)+39*(a : ℝ))+812*14+488,by positivity,?_⟩
  intro R
  let x : ℝ := (R : ℝ)+1
  let y : ℝ := x^(1+ε)
  let z : ℝ := 1+(Nat.log2 (2*R+1) : ℝ)
  let m := 34*R+4
  have hx : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hy : x ≤ y := by
    nth_rw 1 [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hz : 1 ≤ z := by dsimp only [z]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 (2*R+1))]
  have hSmall : ((m : ℝ)+1) ≤ 39*x := by dsimp only [m,x]; push_cast; linarith
  have hCost : (W m : ℝ) ≤ B*39^(1+ε)*y := by
    calc
      _ ≤ B*((m : ℝ)+1)^(1+ε) := hBound m
      _ ≤ B*(39*x)^(1+ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hSmall (by positivity)) hB
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 39) (by positivity)]; ring
  have hPow : 2*m+1 ≤ 128*(2*R+1) := by dsimp only [m]; omega
  have hLogN : Nat.log2 (2*m+1) ≤ 7+Nat.log2 (2*R+1) := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*R+1)
    have ht : 2*m+1 < 2^(7+(Nat.log 2 (2*R+1)).succ) := by
      rw [pow_add,show (2:ℕ)^7 = 128 from rfl]
      exact hPow.trans_lt (Nat.mul_lt_mul_of_pos_left h (by decide))
    have h' := Nat.log_lt_of_lt_pow (by omega) ht
    omega
  have hLog : 1+(Nat.log2 (2*m+1) : ℝ) ≤ 8*z := by
    have hCast : (Nat.log2 (2*m+1) : ℝ) ≤ 7+(Nat.log2 (2*R+1) : ℝ) := by exact_mod_cast hLogN
    dsimp only [z]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 (2*R+1))]
  have hOne : 1 ≤ y*z := by have := hx.trans hy; nlinarith
  have hYZ : y ≤ y*z := by have := hx.trans hy; nlinarith
  have hCall : (callEnvelope solver W m : ℝ) ≤ ((c : ℝ)*B*39^(1+ε)+39*(a : ℝ))*(y*z) := by
    unfold callEnvelope
    push_cast
    change (c : ℝ)*((W m : ℝ)+(14+10*(solver.wordConstant : ℝ))*((m : ℝ)+1))+
      131*((m : ℝ)+1)+822*((m : ℝ)+1)*(1+(Nat.log2 (2*m+1) : ℝ)) ≤ _
    have hyz' : x ≤ y*z := hy.trans hYZ
    have hLin : (m : ℝ)+1 ≤ 39*(y*z) := hSmall.trans (mul_le_mul_of_nonneg_left hyz' (by norm_num))
    have hEnc : ((m : ℝ)+1)*(1+(Nat.log2 (2*m+1) : ℝ)) ≤ (39*y)*(8*z) :=
      mul_le_mul (hSmall.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hLog (by positivity)
        (by have := hx.trans hy; positivity)
    have hCost' := hCost.trans (mul_le_mul_of_nonneg_left hYZ (by positivity : 0 ≤ B*39^(1+ε)))
    have h := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hCost' (mul_le_mul_of_nonneg_left hLin
        (by positivity : 0 ≤ 14+10*(solver.wordConstant : ℝ)))) (Nat.cast_nonneg c))
      (mul_le_mul_of_nonneg_left hLin (by norm_num : (0:ℝ) ≤ 131)))
      (mul_le_mul_of_nonneg_left hEnc (by norm_num : (0:ℝ) ≤ 822))
    dsimp only [a]
    push_cast
    rw [mul_assoc 822]
    exact h.trans (le_of_eq (by ring))
  have hRows : (13*(R : ℝ)+1) ≤ 14*(y*z) := by
    have h : (13*(R : ℝ)+1) ≤ 14*x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) R]
    exact h.trans (mul_le_mul_of_nonneg_left (hy.trans hYZ) (by norm_num))
  unfold coverEnvelope
  push_cast
  change 2*(callEnvelope solver W m : ℝ)+812*(13*(R : ℝ)+1)+488 ≤ _
  calc
    _ ≤ 2*(((c : ℝ)*B*39^(1+ε)+39*(a : ℝ))*(y*z))+812*(14*(y*z))+488*(y*z) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCall (by norm_num))
        (mul_le_mul_of_nonneg_left hRows (by norm_num))) (by linarith)
    _ = _ := by change _ = _*y*z; ring

/-- From the prepared field tapes, the actual two-call host has almost-linear
work in the number of raw input records represented by those tapes. -/
theorem WordRAMCostedSolver.preparedCover_almostLinear (solver : WordRAMCostedSolver) :
    ∃ W : ℕ → ℕ, AlmostLinearWork W ∧ ∀ {records : List (ℕ × ℕ)} {p : Prepared}
      (_hp : p.Matches records) (ell b : ℕ) {mags tape dest pos : ℕ} {mem : ℕ → ℕ},
      let q := preparedSplitRequest p ell
      let I := q.externalInstance
      ListAt mem mags (inputMagnitudes I) → ListAt mem tape (fieldsInput (requestFields I)) →
      mags+(inputMagnitudes I).length ≤ dest → tape+3*(requestFields I).length ≤ dest →
      ZeroFrom mem dest → dest ≤ 2^b → 216*(q.arcs.length+1)^2 < 2^b →
      solver.wordConstant*(2*Nat.log 2 (3*(q.arcs.length+1))+8) ≤ b →
      ∃ (first second : List ℕ) (finish : State) (next firstDecoded secondDecoded cost : ℕ),
        q.ReturnedOptimum first ∧ (preparedPriceRequest p ell first).ReturnedOptimum second ∧
        Runs (b+3) (preparedCoverProgram solver.program solver.wordConstant) (fun _ => false)
          (preparedCoverLayout solver).body (startState [mags,tape,(requestFields I).length,dest] mem pos)
          (.returned next) finish cost ∧
        ListAt finish.mem firstDecoded first ∧ ListAt finish.mem secondDecoded second ∧
        firstDecoded+first.length ≤ secondDecoded ∧ ZeroFrom finish.mem next ∧
        (∀ i < dest, finish.mem i = mem i) ∧ cost ≤ W records.length := by
  obtain ⟨W,hW,hAL,hSolve⟩ := solver.almostLinear_work
  refine ⟨coverEnvelope solver W,coverEnvelope_almostLinear solver hAL,?_⟩
  intro records p hp ell b mags tape dest pos mem q I hMags hTape hMagsBelow hTapeBelow hZero hDest hSpace hGuest
  obtain ⟨first,second,finish,next,f₁,f₂,cost,_,hOpt₁,_,hOpt₂,hRun,hAt₁,hAt₂,hDisj,hFresh,hFrame,hCost⟩ :=
    (preparedCoverLayout solver).runs hp ell b hMags hTape hMagsBelow hTapeBelow hZero hDest hSpace hGuest
  refine ⟨first,second,finish,next,f₁,f₂,cost,hOpt₁,hOpt₂,hRun,hAt₁,hAt₂,hDisj,hFresh,hFrame,hCost.trans ?_⟩
  let r := preparedPriceRequest p ell first
  let R := records.length
  obtain ⟨hD₁,hB₁⟩ := splitRequest_dataBound_rows p ell
  obtain ⟨hD₂,hB₂⟩ := priceRequest_dataBound_rows p ell first
  have hA := preparedCallBound_le q solver W (hSolve q hD₁ hB₁) hD₁ hB₁
  have hB := preparedCallBound_le r solver W (hSolve r hD₂ hB₂) hD₂ hB₂
  obtain ⟨_,hSize₁,hSize₂,_,_⟩ := preparedRequests_resource_bounds hp ell first
  have hStrict : (strictRecords records).length ≤ R := strictRecords_length_le records
  have hSize₁' : q.arcs.length ≤ 13*R+1 := hSize₁.trans (by omega)
  have hSize₂' : r.arcs.length ≤ 34*R+4 := hSize₂.trans (by omega)
  have hMono := callEnvelope_mono solver hW
  have hA' := hA.trans (hMono (show q.arcs.length ≤ 34*R+4 by omega))
  have hB' := hB.trans (hMono hSize₂')
  change preparedCallBound solver q+preparedCallBound solver r+812*q.arcs.length+488 ≤ coverEnvelope solver W R
  unfold coverEnvelope
  omega

/-- A single exact split call already fits a uniform almost-linear
envelope in the length of the represented raw record list. -/
theorem WordRAMCostedSolver.splitCallBound_almostLinear (solver : WordRAMCostedSolver) :
    ∃ W : ℕ → ℕ, AlmostLinearWork W ∧ ∀ {records : List (ℕ × ℕ)} {p : Prepared},
      p.Matches records → ∀ ell, preparedCallBound solver (preparedSplitRequest p ell) ≤ W records.length := by
  obtain ⟨W,hMono,hLinear,hSolve⟩ := solver.almostLinear_work
  refine ⟨coverEnvelope solver W,coverEnvelope_almostLinear solver hLinear,?_⟩
  intro records p hp ell
  let q := preparedSplitRequest p ell
  obtain ⟨hDim,hData⟩ := splitRequest_dataBound_rows p ell
  have hCost := preparedCallBound_le q solver W (hSolve q hDim hData) hDim hData
  have hSize : q.arcs.length ≤ 13*records.length+1 := by
    dsimp only [q]
    rw [preparedSplitRequest_length,hp.edges_length_eq]
    have hN := hp.size_le
    have hM := strictRecords_length_le records
    omega
  have hCall := hCost.trans (callEnvelope_mono solver hMono (hSize.trans (by omega : _ ≤ 34*records.length+4)))
  change preparedCallBound solver q ≤ coverEnvelope solver W records.length
  unfold coverEnvelope
  omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
