import OnlineReachabilityPreservers.SpanFlip
import OnlineReachabilityPreservers.SpanSpacing

/-! Reversing one of two exterior steps excludes a (g+7)-step segment
even when the competing endpoints are in different blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

theorem rectangle {a : ℕ} {P : Fin p} (al : a+g+7 ≤ w.l)
    (off : ∀ i, a ≤ i → i < a+g+7 → w.r i ≠ P)
    (xy : Before rows P (w.v a) (w.v (a+g+7))) {j : ℕ} (small : j ≤ 2)
    (eq : w.r (a+j) = w.r (a+j+g+4)) : False := by
  have c := w.trigger h (by omega : a+j+g+4 < w.l) eq
  rw [show a+j+g+4 = a+g+j+4 by omega] at eq
  rw [show a+j+g+5 = a+g+j+5 by omega] at c
  interval_cases j
  · have ne := w.neighbors (by omega : a+g+5+1 < w.l)
    obtain ⟨u,r,avoid,len⟩ := w.flip (by omega) (by omega) ne.symm c.2
    have left := eq.trans_ne (w.neighbors (by omega : a+g+4+1 < w.l))
    refine clash h (w.step (a+g+5) (by omega)) (.cons c.1 (.cons xy r)) ?_ ?_
    · simp only [List.mem_cons,not_or]
      exact ⟨left.symm,off _ (by omega) (by omega),avoid⟩
    simp only [List.length_cons]; omega
  · have ne : w.r a ≠ w.r (a+g+6) := by
      intro e
      have x := (w.step a (by omega)).1
      have y := (w.step (a+g+6) (by omega)).2.1
      rw [← e] at y
      exact listBefore_ne xy (h.unique (off _ le_rfl (by omega)) x xy.1 y xy.2.1)
    obtain ⟨u,r,avoid,len⟩ := w.flip (by omega) (by omega) ne c.2
    have left := eq.trans_ne (w.neighbors (by omega : a+g+5+1 < w.l))
    refine clash h (w.step (a+g+6) (by omega)) (.cons c.1 (r.append (.single xy))) ?_ ?_
    · simp only [List.mem_cons,List.mem_append,not_or,List.not_mem_nil,not_false_eq_true,and_true]
      exact ⟨left.symm,avoid,off _ (by omega) (by omega)⟩
    simp only [List.length_cons,List.length_append,List.length_nil]; omega
  have ne := w.neighbors (by omega : a+1 < w.l)
  obtain ⟨u,r,avoid,len⟩ := w.flip (by omega) (by omega) ne c.2
  refine clash h (w.step (a+1) (by omega)) (r.append (.cons xy (.single c.1))) ?_ ?_
  · simp only [List.mem_cons,List.mem_append,not_or,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨avoid,off _ (by omega) (by omega),w.neighbors (by omega)⟩
  simp only [List.length_cons,List.length_append,List.length_nil]; omega

theorem no_seven {a : ℕ} {P : Fin p} (al : a+g+7 ≤ w.l)
    (off : ∀ i, a ≤ i → i < a+g+7 → w.r i ≠ P)
    (xy : Before rows P (w.v a) (w.v (a+g+7))) : False := by
  let v : OtherRowWalk rows P (w.v a) (w.v (a+g+7)) (g+7) :=
    ⟨fun i => w.v (a+i),fun i => w.r (a+i),rfl,congrArg w.v (by omega),fun j hj =>
      ⟨off _ (by omega) (by omega),by simpa only [Nat.add_assoc] using w.step (a+j) (by omega)⟩⟩
  have minimal {l} (q : OtherRowWalk rows P (w.v a) (w.v (a+g+7)) l) : g+7 ≤ l := by
    by_contra! bad
    exact (h.walk_free (by omega) xy).false q
  by_cases large : g+8 ≤ k
  · obtain ⟨i,j,ij,jl,e⟩ := shortest_otherRowWalk_exists_repeat v (fun q => minimal q) h.free xy large
    have ends := shortest_otherRowWalk_repeat_extensions v (fun q => minimal q)
      h.unique h.free (by omega) xy ij jl e
    change w.r (a+i) = w.r (a+j) at e
    have gap := w.spacing h (by omega) (by omega) e
    rw [show a+j = a+i+g+4 by omega] at e
    exact w.rectangle h al off xy (by omega) e
  have := w.small
  omega

end OnlineReachabilityPreservers.Span.Trace
