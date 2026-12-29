import VFTEmulators.Fan
namespace VFTEmulators.Online
open Finset Schedule Node Job
noncomputable section
variable {m d : ℕ} {c : Tape m d} {r j : Job m} {x y : Node m}

set_option maxHeartbeats 1200000 in
theorem no_sp (br : r ≠ bridge) (te : r ≠ test)
    (mem : s((ends r).1,y) ∈ priorEdges c r) (free : y ∉ faults r) : False := by
  obtain ⟨i,_,lt,eq⟩ := prior_iff.mp mem
  cases r <;> cases i <;> simp [time,ends,faults] at br te free lt eq <;> grind

theorem bridge_sides (ma : s(a,x) ∈ priorEdges c bridge) (mb : s(b,y) ∈ priorEdges c bridge) :
    (∃ i, x = leaf i) ∧ y = t := by
  obtain ⟨i,_,lt,eq⟩ := prior_iff.mp ma
  obtain ⟨j,_,lt',eq'⟩ := prior_iff.mp mb
  constructor
  · cases i <;> simp [time,ends] at eq lt; grind
  cases j <;> simp [time,ends] at eq' lt'; grind

theorem bonus_form {e : Sym2 (Node m)} (te : r ≠ test)
    (mem : e ∈ (plan m).bonus (record c) c r) :
    e ∈ insert ((plan m).label r) (priorEdges c r) ∨
      r = bridge ∧ ∃ i, success c i ∧ e = s(leaf i,t) := by
  classical
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp mem
  obtain ⟨_,⟨_,free,_,⟨nx,mx⟩,⟨ny,my⟩⟩,hit⟩ := mem_filter.mp h
  change s((ends r).1,x) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at mx
  change s((ends r).2,y) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at my
  change s(x,y) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) ∨ _
  rcases mem_insert.mp mx with eq|m
  · have h : x = (ends r).2 := by rcases Sym2.eq_iff.mp eq with h|h <;> grind
    exact .inl (h.symm ▸ my)
  rcases mem_insert.mp my with eq|n
  · have h : y = (ends r).1 := by rcases Sym2.eq_iff.mp eq with h|h <;> grind
    exact .inl (by rw [h,show s(x,(ends r).1) = s((ends r).1,x) from Sym2.eq_swap]; exact mem_insert_of_mem m)
  have same : r = bridge := Classical.byContradiction fun bad => no_sp bad te m free
  subst r
  obtain ⟨⟨i,rfl⟩,rfl⟩ := bridge_sides m n
  exact .inr ⟨rfl,i,hit,rfl⟩

theorem classify {e : Sym2 (Node m)} (mem : e ∈ H c r) :
    e ∈ priorEdges c r ∨ m+1 < time r ∧ ∃ i, success c i ∧ e = s(leaf i,t) := by
  rcases mem_union.mp mem with a|a
  · exact .inl a
  obtain ⟨j,mj,hit⟩ := mem_biUnion.mp a
  obtain ⟨take,lt⟩ := ((plan m).past_iff (record c)).mp mj
  change time j < time r at lt
  have te : j ≠ test := by
    intro same
    subst j
    cases r <;> simp [time] at lt <;> omega
  rcases bonus_form te hit with good|⟨rfl,h⟩
  · exact .inl ((Schedule.sp_mono (plan m) (record c) (i := r) (j := j) lt take) good)
  exact .inr ⟨lt,h⟩

theorem no_link (br : r ≠ bridge) (te : r ≠ test) (chosen : take c r)
    (mem : s((ends r).1,y) ∈ H c r) (free : y ∉ faults r) : False := by
  rcases classify mem with a|⟨lt,i,hit,eq⟩
  · exact no_sp br te a free
  cases r <;> simp [time,ends,faults,take] at lt eq free chosen <;> grind

end
end VFTEmulators.Online
