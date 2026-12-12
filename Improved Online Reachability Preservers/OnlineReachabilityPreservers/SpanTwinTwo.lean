import OnlineReachabilityPreservers.SpanOff

/-! Two disjoint spans leaving exactly two exterior steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

set_option maxHeartbeats 2200000 in
theorem twin_two {a b i j : ℕ} (ab : a < b) (bi : b < i) (ij : i < j) (jl : j < w.l)
    (first : w.r a = w.r b) (last : w.r i = w.r j)
    (wide : ∀ ⦃s t⦄, s < t → t < w.l → w.r s = w.r t → t-(s+1) ≤ max (b-(a+1)) (j-(i+1)))
    (two : a + (i-(b+1)) + (w.l-(j+1)) = 2) : False := by
  have bl := bi.trans (ij.trans jl)
  have l := w.small
  have cap := h.high
  have left := w.spacing h ab bl first
  have right := w.spacing h ij jl last
  have dest := (w.step b bl).1
  rw [← first] at dest
  have drop := (w.descending h ab bl first).2
  rw [w.same a (by omega)] at drop
  have trigger := w.active h ab bl.le (by omega) (w.hit a (by omega)) dest
    (fun s as' sb eq => by have := w.spacing h as' (by omega) eq.symm; omega) drop
  obtain ⟨U,flip⟩ := (w.extra (by omega)).trips w trigger
  have u := Trip.single (U := U) (w.live (show a < w.l by omega)) (w.reverse_step h ab bl first)
  have v := Trip.single (U := U) (w.live (show i < w.l by omega)) (w.reverse_step h ij jl last)
  have z := Trip.single (U := U) (show (T w.R).Nonempty from ⟨_,w.endT⟩) w.river
  have mark (t) (f : t < w.l) : (w.r t).val ≠ w.R.val :=
    fun e => w.off h t f (Fin.ext e)
  have diff (s t : ℕ) (st : s < t) (tl : t < w.l)
      (hs : s ≤ a ∨ b < s ∧ s ≤ i ∨ j < s) (ht : t ≤ a ∨ b < t ∧ t ≤ i ∨ j < t) :
      (w.r s).val ≠ (w.r t).val := by
    intro e
    have le := wide st tl (Fin.ext e)
    have gap := w.spacing h st tl (Fin.ext e)
    omega
  have cases : (a = 0 ∧ i = b+1+0 ∧ w.l = j+1+2) ∨
      (a = 0 ∧ i = b+1+1 ∧ w.l = j+1+1) ∨
      (a = 0 ∧ i = b+1+2 ∧ w.l = j+1+0) ∨
      (a = 1 ∧ i = b+1+0 ∧ w.l = j+1+1) ∨
      (a = 1 ∧ i = b+1+1 ∧ w.l = j+1+0) ∨
      (a = 2 ∧ i = b+1+0 ∧ w.l = j+1+0) := by omega
  rcases cases with ⟨ra,ri,rl⟩ | ⟨ra,ri,rl⟩ | ⟨ra,ri,rl⟩ | ⟨ra,ri,rl⟩ | ⟨ra,ri,rl⟩ | ⟨ra,ri,rl⟩
  all_goals subst ra; subst ri; rw [rl] at z
  · refine (((v.join u).join z).join (flip (j+1+1) (by omega) 0 (by decide))).clash h.free (w.live (show (j+1+0) < w.l by omega)) (w.step (j+1+0) (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark (b+1+0) (by omega)
    have r2 := mark (j+1+0) (by omega)
    have r3 := mark (j+1+1) (by omega)
    have d01 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (j+1+1) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (b+1+0) (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (b+1+0) (j+1+1) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (j+1+0) (j+1+1) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((u.join z).join (flip (j+1+0) (by omega) 0 (by decide))).join v).clash h.free (w.live (show (b+1+0) < w.l by omega)) (w.step (b+1+0) (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark (b+1+0) (by omega)
    have r2 := mark (b+1+1) (by omega)
    have r3 := mark (j+1+0) (by omega)
    have d01 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (b+1+0) (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (b+1+0) (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (b+1+1) (j+1+0) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((u.join z).join v).join (flip (b+1+1) (by omega) 0 (by decide))).clash h.free (w.live (show (b+1+0) < w.l by omega)) (w.step (b+1+0) (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark (b+1+0) (by omega)
    have r2 := mark (b+1+1) (by omega)
    have r3 := mark (b+1+2) (by omega)
    have d01 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (b+1+2) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff (b+1+0) (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff (b+1+0) (b+1+2) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (b+1+1) (b+1+2) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((z.join (flip (j+1+0) (by omega) 0 (by decide))).join v).join u).clash h.free (w.live (show 0 < w.l by omega)) (w.step 0 (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark 1 (by omega)
    have r2 := mark (b+1+0) (by omega)
    have r3 := mark (j+1+0) (by omega)
    have d01 := diff 0 1 (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff 1 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff 1 (j+1+0) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (b+1+0) (j+1+0) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((z.join v).join (flip (b+1+0) (by omega) 0 (by decide))).join u).clash h.free (w.live (show 0 < w.l by omega)) (w.step 0 (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark 1 (by omega)
    have r2 := mark (b+1+0) (by omega)
    have r3 := mark (b+1+1) (by omega)
    have d01 := diff 0 1 (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff 1 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d13 := diff 1 (b+1+1) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff (b+1+0) (b+1+1) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega
  · refine (((z.join v).join u).join (flip 1 (by omega) 0 (by decide))).clash h.free (w.live (show 0 < w.l by omega)) (w.step 0 (by omega)) (by omega) ?_
    have r0 := mark 0 (by omega)
    have r1 := mark 1 (by omega)
    have r2 := mark 2 (by omega)
    have r3 := mark (b+1+0) (by omega)
    have d01 := diff 0 1 (by omega) (by omega) (by omega) (by omega)
    have d02 := diff 0 2 (by omega) (by omega) (by omega) (by omega)
    have d03 := diff 0 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d12 := diff 1 2 (by omega) (by omega) (by omega) (by omega)
    have d13 := diff 1 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    have d23 := diff 2 (b+1+0) (by omega) (by omega) (by omega) (by omega)
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,not_or,not_false_eq_true,and_true,Nat.add_right_cancel_iff]
    repeat' first | apply And.intro | assumption | exact Ne.symm (by assumption) | omega

end OnlineReachabilityPreservers.Span.Trace
