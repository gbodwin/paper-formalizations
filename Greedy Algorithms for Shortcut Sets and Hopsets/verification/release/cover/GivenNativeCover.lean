import AssembleCompleteCoverHost
import GivenRawCoverFirst
import FiniteRawDagRank

/- Local projection. The cited solver is a theorem parameter throughout. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput DirectedPaths CanonicalSegments

private theorem nativeCover_dimensions {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) :
    p.labels.size ≤ 2*records.length ∧ (preparedSplitRequest p ell).arcs.length ≤ 13*records.length+1 := by
  have hs := strictRecords_length_le records
  have hu := hp.size_le
  refine ⟨by omega,?_⟩
  rw [preparedSplitRequest_length,hp.edges_length_eq]
  omega

private theorem nativeExtract_limit_le (arena n k m r : ℕ) (hn : n≤2*r) (hk : k≤n) (hm : m≤13*r+1) :
    nativeExtractLimit arena n k m ≤ arena+1024*(r+1)^3 := by
  let x := r+1
  let L := k.log2+1
  let N := 4*n+2
  have hx : 0<x := by omega
  have hN : N≤10*x := by dsimp only [N,x]; omega
  have hM : m≤13*x := by dsimp only [x]; omega
  have hK : k≤2*x := by dsimp only [x]; omega
  have hSmall : n≤2*x := by dsimp only [x]; omega
  have hLog : k.log2≤k := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  have hL : L≤3*x := by dsimp only [L,x] at *; omega
  change arena+N+m+L*N+N+L+L+2*L*k+4*L^2*m+3*k+2*n+1 ≤ arena+1024*x^3
  calc
    _ ≤ arena+10*x+13*x+(3*x)*(10*x)+10*x+3*x+3*x+2*(3*x)*(2*x)+
        4*(3*x)^2*(13*x)+3*(2*x)+2*(2*x)+1 := by gcongr
    _ = arena+49*x+42*x^2+468*x^3+1 := by ring
    _ ≤ _ := by
      have h1 : x≤x^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1≤3 by decide)
      have h2 : x^2≤x^3 := Nat.pow_le_pow_right hx (by decide)
      omega

private theorem nativeExtract_wordSpace (c total ell : ℕ) (records : List (ℕ × ℕ))
    (arena n k m : ℕ) (hn : n≤2*records.length) (hk : k≤n) (hm : m≤13*records.length+1)
    (hArena : arena ≤ 3*2^(wordSize (10*(c+1)) (nativeCoverInput total ell records)-3)) :
    let w := wordSize (10*(c+1)) (nativeCoverInput total ell records)
    nativeExtractLimit arena n k m < 2^w ∧ 16≤2^w ∧ 2^(k.log2+1)<2^w := by
  let input := nativeCoverInput total ell records
  let X := input.length+input.foldr max 0+2
  let q := Nat.log 2 X+1
  let w := wordSize (10*(c+1)) input
  let b := w-3
  have hLen : input.length = 3+2*records.length := by simp [input,nativeCoverInput]; omega
  have hX : X < 2^q := Nat.lt_pow_succ_log_self (by decide) X
  have hFour : 4 ≤ X := by dsimp only [X]; omega
  have hq : 3≤q := by
    have he := Nat.log_mono_right (b := 2) hFour
    change 2 ≤ Nat.log 2 X at he
    dsimp only [q]
    omega
  have hw : w=10*(c+1)*q := rfl
  have hwSize : 10*q≤w := by rw [hw]; exact Nat.mul_le_mul_right _ (by omega)
  have hB : w=b+3 := by dsimp only [b]; omega
  have hSpan : records.length+1 ≤ 2^q := by dsimp only [X] at hX; omega
  have hSpace : 1024*(records.length+1)^3 ≤ 2^b := by
    calc
      _ ≤ 1024*(2^q)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSpan 3)
      _ = 2^(10+q*3) := by rw [pow_add 2 10 (q*3),pow_mul 2 q 3]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [b]; omega)
  have hPow : 2^w=8*2^b := by rw [hB,pow_add]; omega
  have hLimit := nativeExtract_limit_le arena n k m records.length hn hk hm
  have hLive : arena≤3*2^b := hArena
  have hBpos : 0<2^b := Nat.two_pow_pos _
  have hK : k≤X := by dsimp only [X]; omega
  have hDepth : k.log2+1≤q := by rw [Nat.log2_eq_log_two]; exact Nat.succ_le_succ (Nat.log_mono_right hK)
  change nativeExtractLimit arena n k m < 2^w ∧ 16≤2^w ∧ 2^(k.log2+1)<2^w
  refine ⟨by omega,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤w from by omega)
  ·
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hDepth).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show q<w from by omega))

private def nativeCoverOverhead (r : ℕ) : ℕ := 7000*((r+1)*(1+(2*r+1).log2)^2)

private theorem nativeExtract_work_le (n k m r : ℕ) (hn : n≤2*r) (hk : k≤n) (hm : m≤13*r+1) :
    nativeExtractWork n k m+26+50 ≤ nativeCoverOverhead r := by
  let x := r+1
  let z := 1+(2*r+1).log2
  let L := k.log2+1
  let N := 4*n+2
  have hx : 1≤x := by omega
  have hz : 1≤z := by omega
  have hn' : n≤2*x := by dsimp only [x]; omega
  have hk' : k≤2*x := by omega
  have hm' : m≤13*x := by dsimp only [x]; omega
  have hN : N≤10*x := by dsimp only [N]; omega
  have hL : L≤z := by
    have he : k.log2≤(2*r+1).log2 := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    dsimp only [L,z]
    omega
  have hZ2 : z≤z^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<z from by omega) (show 1≤2 from by decide)
  have hxz : x*z≤x*z^2 := Nat.mul_le_mul_left _ hZ2
  have hxx : x≤x*z^2 := by
    nth_rw 1 [← Nat.mul_one x]
    exact Nat.mul_le_mul_left _ (by omega)
  have hzz : z≤x*z^2 := hZ2.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hOne : 1≤x*z^2 := hx.trans hxx
  change (72*L^2+154*L+90)*m+(34*L+84)*N+(36*L+20)*k+
    39*m+93*n+55*k+13*k.log2+250+26+50 ≤ 7000*(x*z^2)
  calc
    _ ≤ (72*z^2+154*z+90)*(13*x)+(34*z+84)*(10*x)+(36*z+20)*(2*x)+
        39*(13*x)+93*(2*x)+55*(2*x)+13*z+250+26+50 := by
      have hlog : k.log2≤z := by dsimp only [L] at hL; omega
      gcongr
    _ = 936*(x*z^2)+2414*(x*z)+2853*x+13*z+326 := by ring
    _ ≤ _ := by omega

private theorem applyWordLog {W : ℕ → ℕ} (hW : AlmostLinearWork W) :
    AlmostLinearWork (fun r => W r*(1+(2*r+1).log2)) := by
  apply almostLinearWork_of_log_factor
  intro ε hε
  obtain ⟨B,hB,hW'⟩ := hW ε hε
  refine ⟨B,hB,?_⟩
  intro m
  push_cast
  exact mul_le_mul_of_nonneg_right (hW' m) (by positivity)

private theorem nativeCoverWork_almostLinear {W : ℕ → ℕ} (hW : AlmostLinearWork W) :
    AlmostLinearWork (fun r => W r + nativeCoverOverhead r) := by
  have hBase : AlmostLinearWork (fun r => r+1) := by
    intro ε hε
    refine ⟨1,by norm_num,?_⟩
    intro r
    push_cast
    rw [one_mul]
    nth_rw 1 [← Real.rpow_one ((r:ℝ)+1)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg r)) (by linarith)
  have hLog := applyWordLog (applyWordLog hBase)
  intro ε hε
  obtain ⟨B,hB,hRaw⟩ := hW ε hε
  obtain ⟨C,hC,hOutput⟩ := hLog ε hε
  refine ⟨B+7000*C,by positivity,?_⟩
  intro r
  have he : nativeCoverOverhead r = 7000*(((r+1)*(1+(2*r+1).log2))*(1+(2*r+1).log2)) := by
    unfold nativeCoverOverhead
    ring
  change ((W r+nativeCoverOverhead r : ℕ) : ℝ) ≤ _
  rw [he]
  push_cast
  have hScaled := mul_le_mul_of_nonneg_left (hOutput r) (show (0:ℝ)≤7000 from by norm_num)
  push_cast at hScaled
  calc
    _ ≤ B*((r:ℝ)+1)^(1+ε)+7000*(C*((r:ℝ)+1)^(1+ε)) := add_le_add (hRaw r) hScaled
    _ = _ := by ring

/-- The linked WordRAM program takes ordinary raw DAG records, calls
the pinned exact solver, and returns the ordered ambient chain lists. -/
theorem givenNativeCover_almostLinear (hFlow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧
      ∀ n ell (records : List (ℕ × ℕ)),
        (∀ e ∈ records, e.1<n ∧ e.2<n) →
        Acyclic (edgeGraph (originalEdges n records)) → 0<ell → ell≤n →
        let input := nativeCoverInput n ell records
        let w := wordSize (10*(solver.wordConstant+1)) input
        ∃ (out : DecodedCover) (work : ℕ),
          RunsTo w (completeNativeCoverProgram solver) input (fun _ => false) (decodedCoverWords out) work ∧
          out.Realizes records n ell ∧ work≤W records.length := by
  obtain ⟨solver,W,hW,hRaw⟩ := givenNativeRawFirst_almostLinear hFlow
  refine ⟨solver,fun r => W r+nativeCoverOverhead r,nativeCoverWork_almostLinear hW,?_⟩
  intro n ell records hRange hAcyclic hEll hTotal input w
  obtain ⟨rank,hRank⟩ := originalEdges_strictRank n records hRange hAcyclic
  obtain ⟨middle,p,first,work,hRun,hMatch,hOpt,hLabels,hValues,hAmounts,hZero,hArena,hTape,hTapeBelow,hN,hK,hWork,
      hCount,hFront⟩ :=
    hRaw completeCoverFinish completeExtractionBodies n ell records rank hRank hRange
  obtain ⟨hSize,hRows⟩ := nativeCover_dimensions hMatch ell
  have hClip : min ell p.labels.size≤p.labels.size := min_le_right _ _
  obtain ⟨hLimit,hWord,hHeight⟩ :=
    nativeExtract_wordSpace solver.wordConstant n ell records (middle.regs 26) p.labels.size
      (min ell p.labels.size) (preparedSplitRequest p ell).arcs.length hSize hClip hRows hArena
  obtain ⟨endState,out,c,hExtract,hOut,hReal,_,hExtractWork⟩ :=
    completeCoverFinish_runs solver records first hMatch hRange hEll hTotal hOpt hLabels hValues
      hAmounts hZero hTape hTapeBelow hN hK hCount hFront hLimit hWord hHeight
  have hA : middle.regs 26 < 2^w := by
    unfold nativeExtractLimit nativeTransportLayout at hLimit
    dsimp only at hLimit
    exact lt_of_le_of_lt (by omega) hLimit
  have hFit := hFront.trans_lt hA
  have hPublic := nativeCoverProgram_runsTo solver completeCoverFinish completeExtractionBodies records
    (decodedCoverWords out) hFit hRun hExtract hOut
  have hExtra := nativeExtract_work_le p.labels.size (min ell p.labels.size)
    (preparedSplitRequest p ell).arcs.length records.length hSize hClip hRows
  have hC : c+50≤nativeCoverOverhead records.length := by omega
  exact ⟨out,work+c+50,hPublic,hReal,by simpa only [Nat.add_assoc] using Nat.add_le_add hWork hC⟩

#print axioms givenNativeCover_almostLinear

end GreedyShortcuts.ChainCoverFlow.SparseInput
