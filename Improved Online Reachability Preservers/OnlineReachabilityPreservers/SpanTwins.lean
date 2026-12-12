import OnlineReachabilityPreservers.SpanOrder

/-! Two disjoint spans force a directed triangle or a competing three-step walk. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

theorem reverse_step {a b : ℕ} (ab : a < b) (bl : b < w.l) (eq : w.r a = w.r b) :
    Before rows (w.r a) (w.v (b+1)) (w.v a) := by
  have d := (w.descending h ab bl eq).2
  have e := w.same b bl
  have endB := (w.step b bl).2.1
  rw [← eq] at e endB
  rw [e] at d
  exact ⟨endB,(w.step a (by omega)).1,lt_of_not_ge fun le => d.not_ge (Nat.div_le_div_right le)⟩

theorem overlap {a b i j : ℕ} (ab : a < b) (bi : b < i) (ij : i < j) (jl : j < w.l)
    (first : w.r a = w.r b) (last : w.r i = w.r j) : False := by
  have bl := bi.trans (ij.trans jl)
  have l := w.small.trans h.high
  have left := (w.descending h ab bl first).1
  have right := (w.descending h ij jl last).1
  have u := w.reverse_step h ab bl first
  have v := w.reverse_step h ij jl last
  by_cases prefixStep : 0 < a
  · have al : a = 1 := by omega
    have neq : w.r 0 ≠ w.r i := by
      intro e
      have := w.narrow h (by omega) jl (e.trans last)
      omega
    rw [show b+1 = i by omega,al] at u
    rw [show j+1 = w.l by omega] at v
    refine clash h (w.step 0 (by omega)) (.cons w.river (.cons v (.single u))) ?_ (by simp)
    simp only [List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨w.off h _ (by omega),neq,w.neighbors (by omega)⟩
  have az : a = 0 := by omega
  subst a
  by_cases suffixStep : j+1 < w.l
  · have neq : w.r (j+1) ≠ w.r 0 := by
      intro e
      have := w.narrow h (by omega) suffixStep e.symm
      omega
    have diff := last.trans_ne (w.neighbors suffixStep)
    rw [show b+1 = i by omega] at u
    have endStep := w.step _ suffixStep
    rw [show j+1+1 = w.l by omega] at endStep
    refine clash h endStep (.cons v (.cons u (.single w.river))) ?_ (by simp)
    simp only [List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨diff.symm,neq,w.off h _ suffixStep⟩
  rw [show j+1 = w.l by omega] at v
  by_cases adjacent : b+1 = i
  · rw [adjacent] at u
    have distinct := first.trans_ne (show w.r b ≠ w.r i by rw [← adjacent]; exact w.neighbors (by omega))
    refine h.cycle w.river (.cons v (.single u)) ?_ ?_ (by simp)
    · simpa using distinct.symm
    simp only [List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨(w.off h i (by omega)).symm,(w.off h 0 (by omega)).symm⟩
  have diff := first.trans_ne (w.neighbors (by omega : b+1 < w.l))
  have gap := w.step (b+1) (by omega)
  have e : b+1+1 = i := by omega
  rw [e] at gap
  refine clash h gap (.cons u (.cons w.river (.single v))) ?_ (by simp)
  simp only [List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,and_true]
  exact ⟨diff.symm,w.off h _ (by omega),by rw [← e]; exact w.neighbors (by omega)⟩

end OnlineReachabilityPreservers.Span.Trace
