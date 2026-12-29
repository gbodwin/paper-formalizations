import Clip
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}


def medScan := doFor 7 2 (2*r 12) fun j => guard (j <ₛ r 6) (medBody j)
def medPrefix := put 6 0 >>ₛ pushMedian 0 (2*r 12)
def tailCmd := medPrefix >>ₛ medScan
variable {p : ℕ → ℕ}

theorem med_job (R : RangeOK seedMem c) (hd : d < slots seedMem c) (hl : l ≤ 2*c.n)
    (s : Points seedMem c m d l p) (reg : register m 7=i)
    (tape : ShortcutRAM.Dense.Tape MQ m i ((a,k)::xs))
    (hi : i+((a,k)::xs).length ≤ 2*c.n) (low : a+k ≤ l) (on : 1 < k) :
    let z := act c (medBody (r 7)) m
    Points seedMem c z d l p ∧
    ShortcutRAM.Dense.Tape MQ z (i+1) (xs ++ ((mid p).children (a,k)).filter (mid p).active) ∧
    Ink seedMem c d m z ((mid p).localEdge (a,k)) ∧
    time c (medBody (r 7)) m + pool medianCredit ((mid p).children (a,k)) ≤ medianCredit (a,k) := by
  have job : MedJob seedMem c d l p i a k xs m := ⟨s,reg,tape⟩
  obtain ⟨j1,e1⟩ := left_ink R hd hl (by omega) low on job
  obtain ⟨j2,e2⟩ := right_ink R hd hl (by omega) low on j1
  refine ⟨s.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  dsimp only [medBody];rw [seq_act,seq_act]
  refine ⟨med_children j2 (by omega) hi,
    (e1.seq e2 (U:=(mid p).localEdge (a,k)) (fun _ => Iff.rfl)).after _ (by decide),?_⟩
  have v := med_read (c:=c) tape reg (by omega) (by omega)
  have w := med_read (c:=c) j1.2.2 j1.2.1 (by omega) (by omega)
  let t := act c (leftFan (r 7)) m
  let u := act c (rightFan (r 7)) t
  have a1 : time c (leftFan (r 7)) m ≤ 1024+1024*(k/2) :=
    simple_loop 8 2 v.half.le (fun j => emit (r 3) (point (ma (r 7)+j)) (point (mp (r 7))))
      (by decide) (by decide) (by decide)
  have a2 : time c (rightFan (r 7)) t ≤ 1024+1024*(k-k/2-1) :=
    simple_loop 8 2 w.rest.le (fun j => emit (r 3) (point (mp (r 7))) (point (mp (r 7)+1+j)))
      (by decide) (by decide) (by decide)
  have a3 := flat (k:=1024) c (enqueueLeft (r 7) >>ₛ enqueueRight (r 7)) u (by decide) (by decide)
  have a4 := mid_split a k p on
  rw [seq_cost,seq_cost]
  unfold u t at *;omega

theorem med_scan (R : RangeOK seedMem c) (hd : d < slots seedMem c) (pts : Points seedMem c m d l p)
    (tape : ShortcutRAM.Dense.Tape MQ m 0 ((mid p).keep (0,l)))
    (e : (2*r 12).eval c m=l) (hl : l ≤ 2*c.n) :
    Ink seedMem c d m (act c medScan m) ((mid p).run (2*c.n) ((mid p).keep (0,l))) ∧
      time c medScan m ≤ 16+24*l+medianCredit (0,l) := by
  apply clip (.inr rfl) (med_law p (0,0) l) 7 2 (by decide) (by decide) e
    (by omega) hl hl medBody (fun t => Points seedMem c t d l p) pts
    (fun _ s _ => s.reg (by decide) (by decide) (by decide) _) tape le_rfl medianCredit
  rintro i t ⟨a,k⟩ ys s reg b hi low on
  exact med_job R hd hl s reg b hi low (of_decide_eq_true on)

theorem tail_exact (R : RangeOK seedMem c) (hd : d < slots seedMem c)
    (pts : Points seedMem c m d (2*l) p) (el : register m 12=l) (hl : l ≤ c.n) :
    Ink seedMem c d m (act c tailCmd m) ((mid p).run (2*c.n) ((mid p).keep (0,2*l))) ∧
      time c tailCmd m ≤ 1024+48*l+medianCredit (0,2*l) := by
  have h := space c
  have ev {t : Mem} (e : register t 12=l) : (2*r 12).eval c t=2*l := by
    rw [evalmul,readR (by decide) e (by unfold Fits;omega),show (2:E).eval c t=2 from rfl]
    exact h.fits (by omega)
  have s := pts.fixed medPrefix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q : ShortcutRAM.Dense.Tape MQ (act c medPrefix m) 0 ((mid p).keep (0,2*l)) := by
    let z := act c (put 6 0) m
    have base : ShortcutRAM.Dense.Tape MQ z 0 [] := by
      refine ⟨?_,by simp⟩
      change register (act c (put 6 0) m) 6 = 0
      rw [put_act h (by decide)];exact set_get h (by decide) (x:=0) (by omega)
    have reg : register z 12=l := (reg_fixed h _ _ (by decide)).trans el
    have t := enqueue_exact (a:=0) (v:=0) base (.inr rfl) (by unfold Fits;simp;omega)
      (by unfold Fits;omega) (by unfold Fits;omega) rfl (ev reg)
      (ev ((read_other (by decide : MQ.bank%256≠0%256)).trans reg))
    have eq : (mid p).keep (0,2*l) = keepQ MQ 0 (2*l) := by
      by_cases on : 1 < 2*l <;> simp [Schedule.keep,keepQ,mid,MQ,on]
    rw [medPrefix,seq_act,eq];exact t
  obtain ⟨ink,cost⟩ := med_scan R hd s q (ev ((reg_fixed h _ _ (by decide)).trans el)) (by omega)
  rw [tailCmd,seq_act,seq_cost]
  have := flat (k:=512) c medPrefix m (by decide) (by decide)
  exact ⟨Ink.before (by decide) ink,by omega⟩
end ShortcutRAM.Fast
