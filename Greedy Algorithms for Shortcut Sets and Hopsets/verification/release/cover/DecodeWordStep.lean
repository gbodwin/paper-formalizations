import WordRAM.Model
import MinCostFlow.Statement.Problem

/-! The machine operation at the center of the chain-cover decoder.
It consumes one nonnegative amount whose magnitude occupies one limb,
or no limbs for zero. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

private def offset (i : ℕ) : Expr := .bin .add (.reg 0) (.const i)

/-- Read the digit count at the source pointer in register zero, write
the amount at the output pointer in register one, and return the next
source pointer. The caller supplies a valid solver answer. -/
def decodeAmount : Stmt :=
  .seq (.assign 2 (.load (offset 1)))
    (.seq (.cond (.reg 2) (.store (.reg 1) (.load (offset 2))) (.store (.reg 1) (.const 0)))
      (.ret (.bin .add (offset 2) (.reg 2))))

private theorem exec_zero {w fuel : ℕ} {p : Program} {ω : ℕ → Bool} {st : State}
    {src dst : ℕ} (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst)
    (h2 : src+2 < 2^w) (hCount : st.mem (src+1) = 0) (hf : 4 ≤ fuel) :
    exec w p ω fuel decodeAmount st = some (.returned (src+2),
      { st with regs := Function.update st.regs 2 0, mem := Function.update st.mem dst 0 },18) := by
  have h1 : src+1 < 2^w := by omega
  have hconst : 2 < 2^w := by omega
  rw [show fuel = fuel-4+4 from (Nat.sub_add_cancel hf).symm]
  simp [decodeAmount,offset,exec,Expr.eval,Expr.size,BinOp.eval,hSrc,hDst,h1,h2,hconst,
    show 1 < 2^w by omega,hCount]

private theorem exec_one {w fuel : ℕ} {p : Program} {ω : ℕ → Bool} {st : State}
    {src dst val : ℕ} (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst)
    (h3 : src+3 < 2^w) (hCount : st.mem (src+1) = 1) (hValue : st.mem (src+2) = val)
    (hf : 4 ≤ fuel) :
    exec w p ω fuel decodeAmount st = some (.returned (src+3),
      { st with regs := Function.update st.regs 2 1, mem := Function.update st.mem dst val },21) := by
  have h1 : src+1 < 2^w := by omega
  have h2 : src+2 < 2^w := by omega
  have hconst : 2 < 2^w := by omega
  rw [show fuel = fuel-4+4 from (Nat.sub_add_cancel hf).symm]
  simp [decodeAmount,offset,exec,Expr.eval,Expr.size,BinOp.eval,hSrc,hDst,h1,h2,hconst,
    show 1 < 2^w by omega,hCount,hValue,show src+2+1 = src+3 by omega,h3]

/-- With encoded input, the procedure writes the exact value at the
destination, preserves all other addresses, and advances by the literal
encoded length in at most 21 steps. -/
theorem decodeAmount_exec {w width fuel : ℕ} {p : Program} {ω : ℕ → Bool} {st : State}
    {src dst val : ℕ} (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst)
    (hval : val < 2^width)
    (hFit : src+(MinCostFlow.encodeInt width (Int.ofNat val)).length < 2^w)
    (hMem : ∀ i (hi : i < (MinCostFlow.encodeInt width (Int.ofNat val)).length),
      st.mem (src+i) = (MinCostFlow.encodeInt width (Int.ofNat val))[i])
    (hf : 4 ≤ fuel) :
    ∃ out steps, exec w p ω fuel decodeAmount st = some
      (.returned (src+(MinCostFlow.encodeInt width (Int.ofNat val)).length),out,steps) ∧
      out.mem = Function.update st.mem dst val ∧ steps ≤ 21 := by
  by_cases hz : val = 0
  · subst val
    have hWords : MinCostFlow.encodeInt width (Int.ofNat 0) = [0,0] := by
      simp [MinCostFlow.encodeInt]
    rw [hWords] at hFit hMem ⊢
    exact ⟨_,_,exec_zero hSrc hDst hFit (hMem 1 (by decide)) hf,rfl,by decide⟩
  · have hWords : MinCostFlow.encodeInt width (Int.ofNat val) = [0,1,val] := by
      have hNonnegative : ¬ (Int.ofNat val < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      unfold MinCostFlow.encodeInt
      rw [ite_eq_right hNonnegative]
      change 0 :: (Nat.digits (2^width) val).length :: Nat.digits (2^width) val = _
      rw [Nat.digits_of_lt _ _ hz hval]
      rfl
    rw [hWords] at hFit hMem ⊢
    exact ⟨_,_,exec_one hSrc hDst hFit (hMem 1 (by simp)) (hMem 2 (by simp)) hf,rfl,by decide⟩

/-- In the model, a call to the decoder consumes three additional
steps and returns the advanced pointer in the caller's register zero. -/
theorem call_decodeAmount_exec {w width fuel proc : ℕ} {p : Program} {ω : ℕ → Bool}
    {st : State} {src dst val : ℕ} (hProc : p.procs[proc]? = some decodeAmount)
    (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst) (hval : val < 2^width)
    (hFit : src+(MinCostFlow.encodeInt width (Int.ofNat val)).length < 2^w)
    (hMem : ∀ i (hi : i < (MinCostFlow.encodeInt width (Int.ofNat val)).length),
      st.mem (src+i) = (MinCostFlow.encodeInt width (Int.ofNat val))[i])
    (hf : 5 ≤ fuel) :
    ∃ out steps, exec w p ω fuel (.call 0 proc [.reg 0,.reg 1]) st = some (.normal,out,steps) ∧
      out.mem = Function.update st.mem dst val ∧
      out.regs = Function.update st.regs 0 (src+(MinCostFlow.encodeInt width (Int.ofNat val)).length) ∧
      steps ≤ 24 := by
  cases fuel with
  | zero => omega
  | succ k =>
    let callee := {st with regs := fun i => ([src,dst] : List ℕ).getD i 0}
    have hmem : ∀ i (hi : i < (MinCostFlow.encodeInt width (Int.ofNat val)).length),
        callee.mem (src+i) = (MinCostFlow.encodeInt width (Int.ofNat val))[i] := hMem
    obtain ⟨after,steps,hExec,hOut,hSteps⟩ := decodeAmount_exec (st := callee) (p := p) (ω := ω)
      (fuel := k) (dst := dst) (by simp [callee]) (by simp [callee]) hval hFit hmem (by omega)
    refine ⟨{after with regs := Function.update st.regs 0 _},steps+3,?_,hOut,rfl,by omega⟩
    simp only [exec,evalArgs,Expr.eval,hSrc,hDst,hProc,argsSize,Expr.size]
    rw [hExec]
    simp [Nat.add_comm,Nat.add_left_comm]

private def advanceAmount (decoder : ℕ) : Stmt :=
  .seq (.call 0 decoder [.reg 0,.reg 1])
    (.seq (.assign 1 (.bin .add (.reg 1) (.const 1)))
      (.assign 2 (.bin .sub (.reg 2) (.const 1))))

/-- Registers zero and one are the input and output pointers. Register
two holds the number of unread amounts. -/
def decodeAmountsLoop (decoder : ℕ) : Stmt := .loop (.reg 2) (advanceAmount decoder)

private theorem advanceAmount_exec {w width fuel proc : ℕ} {p : Program} {ω : ℕ → Bool}
    {st : State} {src dst val count : ℕ} (hProc : p.procs[proc]? = some decodeAmount)
    (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst) (hCount : st.regs 2 = count)
    (hval : val < 2^width) (hFit : src+(MinCostFlow.encodeInt width (Int.ofNat val)).length < 2^w)
    (hDstFit : dst+1 < 2^w) (hCountFit : count < 2^w)
    (hMem : ∀ i (hi : i < (MinCostFlow.encodeInt width (Int.ofNat val)).length),
      st.mem (src+i) = (MinCostFlow.encodeInt width (Int.ofNat val))[i])
    (hf : 6 ≤ fuel) :
    ∃ out cost, exec w p ω fuel (advanceAmount proc) st = some (.normal,out,cost) ∧
      out.mem = Function.update st.mem dst val ∧
      out.regs 0 = src+(MinCostFlow.encodeInt width (Int.ofNat val)).length ∧
      out.regs 1 = dst+1 ∧ out.regs 2 = count-1 ∧ cost ≤ 34 := by
  cases fuel with
  | zero => omega
  | succ k =>
    obtain ⟨mid,cost,hExec,hWritten,hRegs,hCost⟩ := call_decodeAmount_exec (st := st) (p := p)
      (ω := ω) (fuel := k) hProc hSrc hDst hval hFit hMem (by omega)
    let next := {mid with regs := Function.update (Function.update mid.regs 1 (dst+1)) 2 (count-1)}
    refine ⟨next,cost+10,?_,hWritten,?_,by simp [next],by simp [next],by omega⟩
    · have hOne : 1 < 2^w := by omega
      have hRemaining : count-1 < 2^w := by omega
      simp only [advanceAmount,exec,hExec]
      rw [show k = k-2+2 from (Nat.sub_add_cancel (by omega : 2 ≤ k)).symm]
      simp [next,exec,Expr.eval,Expr.size,BinOp.eval,hRegs,hDst,hCount,hOne,hRemaining,hDstFit,
        Nat.add_comm,Nat.add_left_comm]
    · simp [next,hRegs]

def amountsWords (width : ℕ) (values : List ℕ) : List ℕ :=
  values.flatMap (fun value => MinCostFlow.encodeInt width (Int.ofNat value))

def Stores (mem : ℕ → ℕ) (start : ℕ) (words : List ℕ) : Prop :=
  ∀ i (hi : i < words.length), mem (start+i) = words[i]

private theorem stores_left {mem : ℕ → ℕ} {src : ℕ} {head tail : List ℕ}
    (h : Stores mem src (head++tail)) : Stores mem src head := by
  intro i hi
  have he := h i (by simp only [List.length_append]; omega)
  simpa only [List.getElem_append_left hi] using he

private theorem stores_right {mem : ℕ → ℕ} {src : ℕ} {head tail : List ℕ}
    (h : Stores mem src (head++tail)) : Stores mem (src+head.length) tail := by
  intro i hi
  have he := h (head.length+i) (by simp only [List.length_append]; omega)
  simpa only [List.getElem_append_right (by omega : head.length ≤ head.length+i),
    Nat.add_sub_cancel_left,Nat.add_assoc] using he

/-- The actual decoder loop on disjoint buffers. It writes one word
per packed amount and uses at most 36 steps per amount plus the final
loop test. It leaves every address outside the output buffer intact. -/
theorem decodeAmountsLoop_exec {w width fuel proc : ℕ} {p : Program} {ω : ℕ → Bool}
    (hProc : p.procs[proc]? = some decodeAmount) (values : List ℕ) {st : State} {src dst : ℕ}
    (hSrc : st.regs 0 = src) (hDst : st.regs 1 = dst) (hCount : st.regs 2 = values.length)
    (hval : ∀ a ∈ values, a < 2^width) (hMem : Stores st.mem src (amountsWords width values))
    (hSeparate : src+(amountsWords width values).length ≤ dst) (hFit : dst+values.length < 2^w)
    (hFuel : values.length+7 ≤ fuel) :
    ∃ out cost, exec w p ω fuel (decodeAmountsLoop proc) st = some (.normal,out,cost) ∧
      Stores out.mem dst values ∧
      (∀ a, a < dst ∨ dst+values.length ≤ a → out.mem a = st.mem a) ∧
      out.regs 0 = src+(amountsWords width values).length ∧
      out.regs 1 = dst+values.length ∧ out.regs 2 = 0 ∧ cost ≤ 36*values.length+2 := by
  induction values generalizing fuel st src dst with
  | nil =>
    cases fuel with
    | zero => simp at hFuel
    | succ k =>
      refine ⟨st,2,?_,?_,fun _ _ => rfl,?_,?_,hCount,by omega⟩
      · simp [decodeAmountsLoop,exec,Expr.eval,Expr.size,hCount]
      · simp [Stores]
      · simpa [amountsWords] using hSrc
      · simpa using hDst
  | cons val tail ih =>
    cases fuel with
    | zero => simp at hFuel
    | succ k =>
      let first := MinCostFlow.encodeInt width (Int.ofNat val)
      let rest := amountsWords width tail
      have hWords : amountsWords width (val::tail) = first++rest := rfl
      rw [hWords,List.length_append] at hSeparate
      have hSplit : Stores st.mem src (first++rest) := hWords ▸ hMem
      have hAt : src+first.length < 2^w := by omega
      have hDstFit : dst+1 < 2^w := by simp only [List.length_cons] at hFit; omega
      have hCountFit : (val::tail).length < 2^w := by omega
      obtain ⟨mid,cost,hBody,hMid,h0,h1,h2,hCost⟩ := advanceAmount_exec
        (fuel := k) (ω := ω) hProc hSrc hDst hCount (hval val List.mem_cons_self) hAt hDstFit
        hCountFit (stores_left hSplit) (by simp only [List.length_cons] at hFuel; omega)
      have hRest : Stores mid.mem (src+first.length) rest := by
        intro i hi
        rw [hMid,Function.update_of_ne (by omega : src+first.length+i ≠ dst)]
        exact stores_right hSplit i hi
      have hTail : ∀ a ∈ tail, a < 2^width := fun a ha => hval a (List.mem_cons_of_mem val ha)
      have hTailSep : (src+first.length)+rest.length ≤ dst+1 := by omega
      have hTailFit : (dst+1)+tail.length < 2^w := by simp only [List.length_cons] at hFit; omega
      have hTailFuel : tail.length+7 ≤ k := by simp only [List.length_cons] at hFuel; omega
      obtain ⟨out,tailCost,hLoop,hDecoded,hUntouched,hEnd0,hEnd1,hEnd2,hTailCost⟩ :=
        ih (fuel := k) (src := src+first.length) (dst := dst+1)
          h0 h1 (by simpa using h2) hTail hRest hTailSep hTailFit hTailFuel
      refine ⟨out,cost+tailCost+2,?_,?_,?_,?_,?_,hEnd2,?_⟩
      · simp only [decodeAmountsLoop,exec,Expr.eval,Expr.size,hCount,List.length_cons,
          Nat.succ_ne_zero,hBody]
        unfold decodeAmountsLoop at hLoop
        simp only [ite_false,hLoop,Option.some.injEq,Prod.mk.injEq,true_and]
        omega
      · intro i hi
        cases i with
        | zero =>
          rw [Nat.add_zero,hUntouched dst (Or.inl (by omega)),hMid,Function.update_self]
          rfl
        | succ i =>
          have hi' : i < tail.length := by simp only [List.length_cons] at hi; omega
          rw [show dst+i.succ = dst+1+i by omega,List.getElem_cons_succ]
          exact hDecoded i hi'
      · intro a ha
        rw [hUntouched a (by simp only [List.length_cons] at ha; omega),hMid,
          Function.update_of_ne (by simp only [List.length_cons] at ha; omega : a ≠ dst)]
      · simpa only [hWords,List.length_append,Nat.add_assoc] using hEnd0
      · rw [hEnd1]
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

end GreedyShortcuts.ChainCoverFlow.WordCodec
