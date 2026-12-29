import BlockJob
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}
open PathOutput (endpoint count_le_size endpoint_even endpoint_odd)

def blockStart := put 5 0 >>ₛ pushBlock 0 (len (r 3))
def blockScan := each 4 fun j => guard (j <ₛ r 5) (blockBody j)

theorem enqueue_root (base : Tape BQ m 0 []) (low : l ≤ c.n) (e : (len (r 3)).eval c m = l) :
    Tape BQ (act c (pushBlock 0 (len (r 3))) m) 0 ((block c.n).keep (0,l)) := by
  have e' : (len (r 3)).eval c (wr c m BQ.bank (0+([] : List Pair).length) 0) = l := by
    rw [← e]
    simp only [len,r,E.eval,read_other (by decide : BQ.bank%256≠0%256),
      read_other (by decide : BQ.bank%256≠11%256)]
  have t := enqueue_exact (a:=0) (v:=0) base (.inl rfl) (by unfold Fits;simp;omega)
    (by unfold Fits;omega) (by unfold Fits;omega) rfl e e'
  have eq : (block c.n).keep (0,l) = keepQ BQ 0 (l) := by
    by_cases on : 2 < l <;> simp [Schedule.keep,keepQ,block,BQ,on]
  rw [eq];exact t

theorem initial_tape (R : RangeOK c) (hd : d < slots c) (st : staticRow c m d) :
    Tape BQ (act c blockStart m) 0 ((block c.n).keep (0,Pre.size c d)) := by
  have h := space c
  let z := act c (put 5 0) m
  have base : Tape BQ z 0 [] := by
    refine ⟨?_,by simp⟩
    change register (act c (put 5 0) m) 5 = 0
    rw [put_act h (by decide)];exact set_get h (by decide) (x:=0) (by omega)
  have dd := hd.trans_le R.width
  have low := R.lens _ hd
  have s := st.fixed (put 5 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : (len (r 3)).eval c z = Pre.size c d := by
    rw [len,E.eval,small h dd (by decide) s.2,s.1.2 11 (by decide)];rfl
  rw [blockStart,seq_act];exact enqueue_root base low e

theorem queues (R : RangeOK c) : QueueRefines c := by
  intro d hd m st
  have h := space c
  have low := R.lens _ hd
  have law := block_law _ _ low (0,0) (by simp [adjacent])
  let z := act c blockStart m
  have ev : N.eval c z = c.n := h.fits (x:=c.n) (by omega)
  have ini := st.fixed blockStart (by decide) (by decide) (by decide) (by decide) (by decide)
  have result : Ink c d z (act c blockScan z) (pending c.n (Pre.size c d)) := by
    apply simulate (.inl rfl) law 4 1 (by decide) (by decide) ev (by omega)
      (by omega) blockBody (fun t => staticRow c t d) ini
      (fun _ s _ => s.reg (by decide) (by decide) (by decide) _) (initial_tape R hd st)
    · unfold Schedule.keep;split
      · rename_i e;simpa [Jobs] using e
      simp [Jobs]
    · unfold Schedule.keep;split
      · simp [bill,block];omega
      simp [bill]
    rintro i t ⟨a,k⟩ xs s e4 tape lim le on
    exact block_job R hd s e4 tape lim le (of_decide_eq_true on)
  have eq : act c (fifo (r 3)) m = act c blockScan z := by
    simp only [z,fifo,blockStart,seq_act];rfl
  rw [eq]
  exact Ink.before (z:=blockStart) (by decide) result
end ShortcutRAM.Dense
