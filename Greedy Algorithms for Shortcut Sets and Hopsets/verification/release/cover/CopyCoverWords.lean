import EmitCoverOutput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

private def copyOneCoverWord : Stmt :=
  .assign 0 (.bin .sub (.reg 0) (.const 1)) ;;
  .store (.reg 0) (.load (.bin .add (.reg 1) (.reg 0)))

private def copyCoverLoop : Stmt := .loop (.reg 0) copyOneCoverWord

/-- Copy the complete temporary serialization to the standard output
prefix. The original length is returned after the copy. -/
def copyCoverWords : Stmt := copyCoverLoop ;; .ret (.reg 2)

private theorem copyCoverLoop_runs {w src : ℕ} {host : Program} {bits : ℕ → Bool}
    (todo done : List ℕ) {st : State} {length : ℕ}
    (hCounter : st.regs 0 = todo.length) (hBase : st.regs 1 = src) (hLength : st.regs 2 = length)
    (hSource : ListAt st.mem src todo) (hDone : ListAt st.mem todo.length done)
    (hApart : todo.length ≤ src) (hFit : src+todo.length < 2^w) (hOne : 1<2^w) :
    ∃ after work, Runs w host bits copyCoverLoop st .normal after work ∧
      ListAt after.mem 0 (todo++done) ∧ after.regs 2 = length ∧
      work ≤ 13*todo.length+2 := by
  induction todo using List.reverseRecOn generalizing done st with
  | nil =>
    exact ⟨st,2,runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hCounter],rfl,rfl,rfl⟩),
      by simpa using hDone,hLength,by simp⟩
  | append_singleton todo v ih =>
    have hS : (todo++[v]).length = todo.length+1 := by simp
    have hRead : st.mem (src+todo.length) = v := (listAt_cons.mp (listAt_append.mp hSource).2).1
    have hSrcFit : src+todo.length < 2^w := by omega
    have hFitCount : todo.length < 2^w := by omega
    let mid := {st with
      mem := Function.update st.mem todo.length v
      regs := Function.update st.regs 0 todo.length}
    have hStep : Runs w host bits copyOneCoverWord st .normal mid 11 :=
      ⟨2,by simp [copyOneCoverWord,exec,Expr.eval,BinOp.eval,Expr.size,hCounter,hS,hBase,
        mid,hOne,hSrcFit,hFitCount,hRead]⟩
    have hKeep (a : ℕ) (ha : a≠todo.length) : mid.mem a = st.mem a := by simp [mid,Function.update_of_ne ha]
    have hPrefix : ListAt mid.mem src todo := by
      intro i hi
      exact (hKeep _ (by omega)).trans ((listAt_append.mp hSource).1 i hi)
    have hExtend : ListAt mid.mem todo.length (v::done) := by
      apply listAt_cons.mpr
      refine ⟨by simp [mid],?_⟩
      intro i hi
      rw [hKeep _ (by omega),← hS]
      exact hDone i hi
    obtain ⟨after,work,hRun,hWords,hEnd,hCost⟩ :=
      ih (v::done) (st := mid) (by simp [mid]) (by simp [mid,hBase]) (by simp [mid,hLength])
        hPrefix hExtend (by omega) (by omega)
    refine ⟨after,work+13,?_,?_,hEnd,by omega⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨todo.length+1,mid,11,work,
        by simp [Expr.eval,hCounter],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · simpa only [List.append_assoc,List.singleton_append] using hWords

theorem copyCoverWords_runs {w src pos : ℕ} {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (words : List ℕ) (hWords : ListAt mem src words) (hApart : words.length ≤ src)
    (hFit : src+words.length < 2^w) (hOne : 1<2^w) :
    ∃ after work, Runs w host bits copyCoverWords
      (startState [words.length,src,words.length] mem pos) (.returned words.length) after work ∧
      ListAt after.mem 0 words ∧ work ≤ 13*words.length+5 := by
  obtain ⟨after,work,hRun,hOut,hReg,hCost⟩ :=
    copyCoverLoop_runs (host := host) (bits := bits) (src := src)
      words [] (st := startState [words.length,src,words.length] mem pos) (length := words.length) rfl rfl rfl
      hWords (by simp [ListAt]) hApart hFit hOne
  have hRet : Runs w host bits (.ret (.reg 2)) after (.returned words.length) after 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hReg],rfl,rfl,rfl⟩
  exact ⟨after,work+3,runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,rfl⟩),
    by simpa only [List.append_nil] using hOut,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
