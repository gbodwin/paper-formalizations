import DirectedFlowCutGap.ShortListTrial

/-! A successful approximate search need not be monotone. Keep its
actual output at the upper endpoint. Only failures rule out smaller
exact targets. -/
namespace DirectedFlowCutGap.OneSidedBisection

structure Result (α : Type) where
  level : ℕ
  value : α
  calls : ℕ

variable {α : Type}

def search (test : ℕ → Option α) : ℕ → ℕ → ℕ → α → Result α
  | 0,_,hi,y => ⟨hi,y,0⟩
  | fuel+1,lo,hi,y =>
    if lo < hi then
      let mid := lo + (hi-lo)/2
      let out := match test mid with
        | some x => search test fuel lo mid x
        | none => search test fuel (mid+1) hi y
      ⟨out.level,out.value,out.calls+1⟩
    else ⟨hi,y,0⟩

theorem spec (test : ℕ → Option α) (Q : ℕ → α → Prop)
    (valid : ∀ k y, test k = some y → Q k y)
    (a : ℕ) (miss : ∀ k, test k = none → k < a)
    (fuel lo hi : ℕ) (y : α) (low : lo ≤ a) (order : lo ≤ hi)
    (gap : hi-lo < 2^fuel) (upper : Q hi y) :
    let z := search test fuel lo hi y
    z.level ≤ a ∧ z.level ≤ hi ∧ Q z.level z.value ∧ z.calls ≤ fuel := by
  induction fuel generalizing lo hi y with
  | zero =>
    rw [pow_zero] at gap
    exact ⟨by simp only [search]; omega,le_rfl,upper,le_rfl⟩
  | succ fuel ih =>
    rw [pow_succ] at gap
    rw [search]
    split
    · let m := lo+(hi-lo)/2
      have middle : lo ≤ m ∧ m < hi := by unfold m; omega
      dsimp only
      cases h : test (lo+(hi-lo)/2) with
      | some x =>
        obtain ⟨target,small,ok,calls⟩ :=
          ih lo m x low middle.1 (by unfold m; omega) (valid m x h)
        exact ⟨target,small.trans middle.2.le,ok,Nat.succ_le_succ calls⟩
      | none =>
        obtain ⟨target,small,ok,calls⟩ :=
          ih (m+1) hi y (miss m h) middle.2 (by unfold m; omega) upper
        exact ⟨target,small,ok,Nat.succ_le_succ calls⟩
    · exact ⟨by dsimp; omega,le_rfl,upper,Nat.zero_le _⟩

end DirectedFlowCutGap.OneSidedBisection
