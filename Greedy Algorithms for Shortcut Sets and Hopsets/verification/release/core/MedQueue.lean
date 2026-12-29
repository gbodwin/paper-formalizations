import Fans
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}

variable {p : ℕ → ℕ}
theorem med_children (job : MedJob c d l p i a k xs m) (lo : a+k ≤ 2*c.n)
    (hi : i+((a,k)::xs).length ≤ 2*c.n) :
    Tape MQ (act c (enqueueLeft (r 7) >>ₛ enqueueRight (r 7)) m) (i+1)
      (xs ++ ((mid p).children (a,k)).filter (mid p).active) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 (by omega) lo
  let z := act c (enqueueLeft (r 7)) m
  have left : Tape MQ z i (((a,k)::xs)++keepQ MQ a (k/2)) :=
    enqueue_exact job.2.2 (.inr rfl) (by unfold Fits;omega) (by unfold Fits;omega)
      (by unfold Fits;omega) v.off v.half ((med_stable c m _ _).1.trans v.half)
  have w := med_read (c:=c) left ((reg_fixed h (enqueueLeft (r 7)) m (by decide)).trans job.2.1)
    (by omega) lo
  have le : (keepQ MQ a (k/2)).length ≤ 1 := by unfold keepQ;split <;> simp
  have right := enqueue_exact left (.inr rfl) (by unfold Fits;rw [List.length_append];omega)
    (by unfold Fits;omega) (by unfold Fits;omega) w.next w.rest ((med_stable c z _ _).2.trans w.rest)
  rw [seq_act]
  have eq : ((mid p).children (a,k)).filter (mid p).active =
      keepQ MQ a (k/2) ++ keepQ MQ (a+k/2+1) (k-k/2-1) := by
    have one (x : Pair) : [x].filter (mid p).active = keepQ MQ x.1 x.2 := by
      rcases x with ⟨a,b⟩;by_cases g : 1 < b <;> simp [mid,keepQ,MQ,g]
    exact (List.filter_append (l₁:=[(a,k/2)]) (l₂:=[(a+k/2+1,k-k/2-1)]) (p:=(mid p).active)).trans
      (congrArg₂ List.append (one _) (one _))
  rw [eq,←List.append_assoc]
  exact Tape.pop right

theorem med_run (R : RangeOK c) (hd : d < slots c) (hl : l ≤ 2*c.n)
    (pts : Points c m d l p) (tape : Tape MQ m 0 ((mid p).keep (0,l))) :
    Ink c d m (act c (median (r 3)) m) ((mid p).run (2*c.n) ((mid p).keep (0,l))) := by
  have h := space c
  have ev : (2*N).eval c m = 2*c.n := by
    change word c (2*word c c.n) = _
    rw [h.fits (x:=c.n) (by omega)];exact h.fits (by omega)
  apply simulate (.inr rfl) (med_law p (0,0) l) 7 2 (by decide) (by decide) ev (by omega)
    le_rfl medBody (fun t => Points c t d l p) pts
    (fun _ s _ => s.reg (by decide) (by decide) (by decide) _) tape
  · unfold Schedule.keep;split
    · rename_i e;simpa [Jobs] using e
    simp [Jobs]
  · unfold Schedule.keep;split
    · simpa [bill,mid] using hl
    simp [bill]
  rintro i t ⟨a,k⟩ ys s reg b hi low on
  change a+k ≤ l at low
  have active : 1 < k := of_decide_eq_true on
  have job : MedJob c d l p i a k ys t := ⟨s,reg,b⟩
  obtain ⟨j1,e1⟩ := left_ink R hd hl (by omega) low active job
  obtain ⟨j2,e2⟩ := right_ink R hd hl (by omega) low active j1
  refine ⟨s.fixed (medBody (r 7)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  dsimp only [medBody]
  rw [seq_act,seq_act]
  exact ⟨med_children j2 (by omega) hi,
    (e1.seq e2 (U:=(mid p).localEdge (a,k)) (fun _ => Iff.rfl)).after _ (by decide)⟩
end ShortcutRAM.Dense
