import OnlineReachabilityPreservers.SpliceTrace

/-! Project a route on distinct pieces to a route on distinct parents. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
local notation "Before" => SourceAudit.BeforeIn
variable {I J V : Type*} [DecidableEq V] {rows : I → List V}
  {pieces : J → List V} {parent : J → I} {h : ℕ}

def Safe (rows : I → List V) (pieces : J → List V) (parent : J → I) (h : ℕ) :=
  ∀ ⦃i j x y a⦄, parent i = parent j → y ∈ pieces i → x ∈ pieces j →
    Before rows (parent i) x y → Route rows y x a → a.Nodup →
    parent i ∉ a → a.length ≤ h → i = j

theorem Safe.forward (safe : Safe rows pieces parent h) {i j x y a r}
    (pi : parent i = r) (pj : parent j = r) (ne : i ≠ j)
    (l : x ∈ pieces i) (w : y ∈ pieces j) (left : x ∈ rows r) (right : y ∈ rows r)
    (path : Route rows x y a) (nd : a.Nodup) (out : r ∉ a) (size : a.length ≤ h) :
    (rows r).idxOf x ≤ (rows r).idxOf y := by
  by_contra! rev
  subst r
  exact ne (safe pj.symm l w ⟨right,left,rev⟩ path nd out size)

theorem compress (safe : Safe rows pieces parent h)
    (pass : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    {x y c} (walk : Route pieces x y c) (nd : c.Nodup) (size : c.length ≤ h) :
    ∃ b, Trace rows pieces parent c x y b ∧ b.Nodup ∧ b.length ≤ c.length := by
  classical
  induction walk with
  | nil => exact ⟨[],.nil _,by simp,by simp⟩
  | @cons i x u y c first _ ih =>
    rw [List.length_cons] at size
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp nd
    obtain ⟨b,t,simple,short⟩ := ih clean (by omega)
    have l : On pieces parent (i::c) (parent i) x := ⟨i,by simp,rfl,first.1⟩
    have step := pass first
    by_cases again : parent i ∈ b
    · obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp again
      obtain ⟨v,w,pre,⟨j,m,eq,on⟩,next,⟨k,mk,ek,wk⟩,tail⟩ := t.cut
      have rot := List.nodup_cons.mp (List.nodup_append_comm.mp simple)
      rw [List.length_append,List.length_cons] at short
      have le := safe.forward rfl eq (fun e => fresh (e ▸ m)) first.2.1 on step.2.1 next.1 pre
        (List.nodup_append.mp rot.2).2.1 (fun hit => rot.1 (List.mem_append.mpr (.inr hit))) (by omega)
      exact ⟨parent i::d,.cons ⟨step.1,next.2.1,step.2.2.trans (le.trans_lt next.2.2)⟩
        l ⟨k,List.mem_cons_of_mem _ mk,ek,wk⟩ (tail.more i),
        (List.nodup_append.mp simple).2.1,by simp only [List.length_cons]; omega⟩
    exact ⟨parent i::b,.cons step l ⟨i,by simp,rfl,first.2.1⟩ (t.more i),
      List.nodup_cons.mpr ⟨again,simple⟩,by simpa only [List.length_cons] using Nat.succ_le_succ short⟩

end OnlineReachabilityPreservers.Detour.Splice
