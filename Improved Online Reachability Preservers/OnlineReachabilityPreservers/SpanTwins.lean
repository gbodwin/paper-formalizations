import OnlineReachabilityPreservers.SpanOrder

/-! Two disjoint repeated pairs in ten steps would force a directed triangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k T) (h : Clean rows k)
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
  rw [show b+1 = i by omega,show a = 0 by omega] at u
  rw [show j+1 = w.l by omega] at v
  exact h.safe w.river v u

end OnlineReachabilityPreservers.Span.Trace
