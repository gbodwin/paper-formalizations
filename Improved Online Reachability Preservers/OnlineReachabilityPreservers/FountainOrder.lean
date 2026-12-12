import OnlineReachabilityPreservers.FountainRows

/-! Every alternative chain targets a two-edge fan and arrives later. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
local notation "Before" => SourceAudit.BeforeIn
variable {m d : ℕ} {a b : V m} {j : I m}

private def height : V m → ℕ
  | .inl k => k.val
  | .inr (i,q) => ![m+2,m+3,i.val+2,0] q

private theorem drops (step' : Before rows j a b) (ne : j ≠ P) : height b ≤ height a := by
  rcases j with ⟨i,h⟩ | z
  · obtain ⟨rfl,rfl⟩ := step.mp step'
    fin_cases h <;> simp [tail,tip,height,x,v,t,w,y] <;> omega
  exact (ne (congrArg Sum.inr (Subsingleton.elim ..))).elim

private theorem no_main (s : Bridge (Before (rows (m := m))) d) : s.river ≠ P := by
  intro e
  have strict := s.riverStep
  rw [e] at strict
  obtain ⟨a,b,u,z,lt⟩ := main_order.mp strict
  have mono (k : Fin (d+2)) : height (s.vertex k) ≤ height (s.vertex 0) := by
    induction k using Fin.induction with
    | zero => exact le_rfl
    | succ i ih => exact (drops (s.arcStep i) (fun h => s.river_ne_arc i (e.trans h.symm))).trans ih
  have h := mono (Fin.last _)
  rw [u,z] at h
  exact lt.not_ge h

private def later : V m → Prop
  | .inl k => 2 ≤ k.val
  | .inr _ => True

private theorem stays (h : Before rows j a b) (ok : later a) : later b := by
  rcases j with ⟨i,c⟩|z
  · obtain ⟨rfl,rfl⟩ := step.mp h
    fin_cases c <;> simp [tip,later,t,w,y]
  have e : (Sum.inr z : I m) = P := congrArg Sum.inr (Subsingleton.elim ..)
  rw [e] at h
  obtain ⟨a,b,rfl,rfl,lt⟩ := main_order.mp h
  exact le_trans ok lt.le

private theorem enter {i : Fin m} {c : Fin 4} (s : Before rows j a (.inr (i,c))) :
    (j = leg i 0 ∧ c = 0) ∨ (j = leg i 2 ∧ c = 1) ∨ (j = leg i 4 ∧ c = 2) ∨
    (j = leg i 6 ∧ c = 3 ∧ a = .inl v) ∨ (j = leg i 7 ∧ c = 3) := by
  rcases j with ⟨k,h⟩|z
  · obtain ⟨rfl,e⟩ := step.mp s
    fin_cases h <;> simp [tip] at e <;> obtain ⟨rfl,rfl⟩ := e <;> simp [tail,leg]
  have e : (Sum.inr z : I m) = P := congrArg Sum.inr (Subsingleton.elim ..)
  rw [e] at s
  obtain ⟨_,_,_,bad,_⟩ := main_order.mp s
  cases bad

private theorem leave {i : Fin m} {c : Fin 4} (s : Before rows j (.inr (i,c)) b) :
    (j = leg i 1 ∧ c = 0) ∨ (j = leg i 3 ∧ c = 1) ∨ (j = leg i 5 ∧ c = 2) := by
  rcases j with ⟨k,h⟩|z
  · obtain ⟨e,rfl⟩ := step.mp s
    fin_cases h <;> simp [tail] at e <;> obtain ⟨rfl,rfl⟩ := e <;> simp [leg]
  have e : (Sum.inr z : I m) = P := congrArg Sum.inr (Subsingleton.elim ..)
  rw [e] at s
  obtain ⟨_,_,bad,_⟩ := main_order.mp s
  cases bad

theorem arrival (s : Bridge (Before (rows (m := m))) d) :
    ∃ i, s.river = leg i 6 ∧ s.arc (Fin.last d) = leg i 7 := by
  have start : Before rows (s.arc 0) (s.vertex 0) (s.vertex (Fin.succ 0)) := s.arcStep 0
  have finish : Before rows (s.arc (Fin.last d)) (s.vertex (Fin.last d).castSucc)
      (s.vertex (Fin.last (d+1))) := s.arcStep (Fin.last d)
  have order := s.riverStep
  have left := s.river_ne_arc 0
  have right := s.river_ne_arc (Fin.last d)
  rcases e : s.river with ⟨i,c⟩|z
  · rw [e] at order left right
    obtain ⟨a,b⟩ := step.mp order
    rw [a] at start
    rw [b] at finish
    fin_cases c
    · have := enter (i := i) (c := 0) finish
      simp [leg] at this
      exact (right this.symm).elim
    · have := leave (i := i) (c := 0) start
      simp [leg] at this
      exact (left this.symm).elim
    · have := enter (i := i) (c := 1) finish
      simp [leg] at this
      exact (right this.symm).elim
    · have := leave (i := i) (c := 1) start
      simp [leg] at this
      exact (left this.symm).elim
    · have := enter (i := i) (c := 2) finish
      simp [leg] at this
      exact (right this.symm).elim
    · have := leave (i := i) (c := 2) start
      simp [leg] at this
      exact (left this.symm).elim
    · have := enter (i := i) (c := 3) finish
      simp [leg] at this
      exact ⟨i,rfl,this.resolve_left fun h => right h.1.symm⟩
    have prev := enter (i := i) (c := 3) finish
    simp [leg] at prev
    have land := (prev.resolve_right fun h => right h.symm).2
    have path (j : Fin (d+2)) : later (s.vertex j) := by
      induction j using Fin.induction with
      | zero => rw [a]; simp [later,tail,x]
      | succ i ih => exact stays (s.arcStep i) ih
    have bad := path (Fin.last d).castSucc
    simp [land,later,v] at bad
  exact (no_main s (e.trans (congrArg Sum.inr (Subsingleton.elim ..)))).elim

end OnlineReachabilityPreservers.Fountain
