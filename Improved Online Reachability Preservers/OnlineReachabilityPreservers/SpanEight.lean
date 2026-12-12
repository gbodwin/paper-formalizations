import OnlineReachabilityPreservers.SpanWindow

/-! An eight-plus-g step prefix or suffix cannot run forward on the river
if the opposite side supplies a minimal active crossing. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

set_option maxHeartbeats 2400000 in
theorem eight {a b : ℕ} (len : b = a+g+8) (bl : b ≤ w.l) (big : 2*g+12 < k)
    (off : ∀ i, a ≤ i → i < b → w.r i ≠ w.R) (forward : Before rows w.R (w.v a) (w.v b))
    (trigger : ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (g+3)) : False := by
  obtain ⟨i,j,ai,gap,jb,eq,diff⟩ := w.window h len bl big off forward
  obtain ⟨U,flip⟩ := (w.extra big).trips w trigger
  have rev := w.reverse_step h (by omega : i < j) (by omega) eq
  have u := Trip.single (U := U) (w.live (show i < w.l by omega)) rev
  have v := Trip.single (U := U) (show (T w.R).Nonempty from ⟨_,w.endT⟩) forward
  have mark (t) (s : a ≤ t) (f : t < b) : (w.r t).val ≠ w.R.val :=
    fun e => off t s f (Fin.ext e)
  have cases : (i = a+0 ∧ b = j+1+0) ∨
      (i = a+0 ∧ b = j+1+1) ∨
      (i = a+1 ∧ b = j+1+0) ∨
      (i = a+0 ∧ b = j+1+2) ∨
      (i = a+1 ∧ b = j+1+1) ∨
      (i = a+2 ∧ b = j+1+0) ∨
      (i = a+0 ∧ b = j+1+3) ∨
      (i = a+1 ∧ b = j+1+2) ∨
      (i = a+2 ∧ b = j+1+1) ∨
      (i = a+3 ∧ b = j+1+0) := by omega
  rcases cases with ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩ | ⟨ri,rb⟩
  all_goals subst i; subst rb
  · exact listBefore_ne forward (h.unique (off _ (by omega) (by omega)).symm forward.1 rev.2.1 forward.2.1 rev.1)
  · refine (u.join v).clash h.free (w.live (show (j+1+0) < w.l by omega)) (w.step (j+1+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (j+1+0) (by omega) (by omega)
    have d01 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption)
  · refine (v.join u).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption)
  · refine ((u.join v).join (flip (j+1+1) (by omega) 0 (by decide))).clash h.free (w.live (show (j+1+0) < w.l by omega)) (w.step (j+1+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (j+1+0) (by omega) (by omega)
    have r2 := mark (j+1+1) (by omega) (by omega)
    have d01 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (j+1+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine ((v.join (flip (j+1+0) (by omega) 0 (by decide))).join u).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have r2 := mark (j+1+0) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (a+1) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine ((v.join u).join (flip (a+1) (by omega) 0 (by decide))).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have r2 := mark (a+2) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (a+1) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((u.join v).join (flip (j+1+2) (by omega) 0 (by decide))).join (flip (j+1+1) (by omega) 1 (by decide))).clash h.free (w.live (show (j+1+0) < w.l by omega)) (w.step (j+1+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (j+1+0) (by omega) (by omega)
    have r2 := mark (j+1+1) (by omega) (by omega)
    have r3 := mark (j+1+2) (by omega) (by omega)
    have d01 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff (a+0) (j+1+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (j+1+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (j+1+0) (j+1+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (j+1+1) (j+1+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((v.join (flip (j+1+1) (by omega) 0 (by decide))).join (flip (j+1+0) (by omega) 1 (by decide))).join u).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have r2 := mark (j+1+0) (by omega) (by omega)
    have r3 := mark (j+1+1) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff (a+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (a+1) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (a+1) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (j+1+0) (j+1+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((v.join (flip (j+1+0) (by omega) 0 (by decide))).join u).join (flip (a+1) (by omega) 1 (by decide))).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have r2 := mark (a+2) (by omega) (by omega)
    have r3 := mark (j+1+0) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff (a+0) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (a+1) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (a+1) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (a+2) (j+1+0) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((v.join u).join (flip (a+2) (by omega) 0 (by decide))).join (flip (a+1) (by omega) 1 (by decide))).clash h.free (w.live (show (a+0) < w.l by omega)) (w.step (a+0) (by omega)) (by omega) ?_
    have r0 := mark (a+0) (by omega) (by omega)
    have r1 := mark (a+1) (by omega) (by omega)
    have r2 := mark (a+2) (by omega) (by omega)
    have r3 := mark (a+3) (by omega) (by omega)
    have d01 := diff (a+0) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff (a+0) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff (a+0) (a+3) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (a+1) (a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (a+1) (a+3) (by omega) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (a+2) (a+3) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega

end OnlineReachabilityPreservers.Span.Trace
