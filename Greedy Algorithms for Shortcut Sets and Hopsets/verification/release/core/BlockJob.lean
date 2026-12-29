import ChunkLoop
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}
open PathOutput (endpoint count_le_size endpoint_even endpoint_odd)

def medTail := put 6 0 >>ₛ pushMedian 0 (2*r 12) >>ₛ median (r 3)

theorem tail_ink {p : ℕ → ℕ} (R : RangeOK c) (hd : d < slots c)
    (pts : Points c m d (2*l) p) (el : register m 12=l) (hl : l ≤ c.n) :
    Ink c d m (act c medTail m) ((mid p).run (2*c.n) ((mid p).keep (0,2*l))) := by
  have h := space c
  let z := act c (put 6 0) m
  have base : Tape MQ z 0 [] := by
    refine ⟨?_,by simp⟩
    change register (act c (put 6 0) m) 6 = 0
    rw [put_act h (by decide)];exact set_get h (by decide) (x:=0) (by omega)
  have reg : register z 12=l := (reg_fixed h _ _ (by decide)).trans el
  have ev {t : Mem} (e : register t 12=l) : (2*r 12).eval c t=2*l := by
    rw [evalmul,readR (by decide) e (by unfold Fits;omega),show (2:E).eval c t=2 from rfl]
    exact h.fits (by omega)
  let add := pushMedian 0 (2*r 12)
  have q : Tape MQ (act c add z) 0 ((mid p).keep (0,2*l)) := by
    have t := enqueue_exact (a:=0) (v:=0) base (.inr rfl) (by unfold Fits;simp;omega)
      (by unfold Fits;omega) (by unfold Fits;omega) rfl (ev reg)
      (ev ((read_other (by decide : MQ.bank%256≠0%256)).trans reg))
    have eq : (mid p).keep (0,2*l) = keepQ MQ 0 (2*l) := by by_cases e : 1 < 2*l <;> simp [Schedule.keep,keepQ,mid,MQ,e]
    rw [eq];exact t
  have s := (pts.fixed (put 6 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).fixed add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [medTail,seq_act,seq_act]
  exact Ink.before (z:=put 6 0) (by decide) (Ink.before (z:=add) (by decide)
    (med_run R hd (by omega) s q))

def blockBody (e : E) := blocks (r 3) (atWord 14 e) (atWord 15 e)
theorem unpack (c : Config) (m : Mem) : act c (blockBody (r 4)) m =
    act c medTail (act c processBlocks (act c setCount (act c logarithm m))) := by
  simp only [blockBody,blocks,logarithm,medTail,seq_act]
  rfl

theorem block_job (R : RangeOK c) (hd : d < slots c) (s : staticRow c m d)
    (e4 : register m 4=i) (p : Tape BQ m i ((a,k)::xs))
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (low : a+k ≤ Pre.size c d) (on : 2 < k) :
    let z := act c (blockBody (r 4)) m
    staticRow c z d ∧ Tape BQ z (i+1) (xs++((block c.n).children (a,k)).filter (block c.n).active) ∧
      Ink c d m z ((block c.n).localEdge (a,k)) := by
  have h := space c
  let b := Nat.clog 2 k
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have le : b ≤ c.n := (clog_lt_input on).le.trans (by have := low.trans (R.lens d hd);omega)
  have val := low.trans (R.lens d hd)
  have head := header_of p e4 (by omega) val
  let t := act c setCount (act c logarithm m)
  have init : ChunkInv c d i a k b xs 0 t := by
    have st := (s.fixed logarithm (by decide) (by decide) (by decide) (by decide) (by decide)).fixed
      setCount (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨⟨st,by simp⟩,(reg_fixed h setCount _ (by decide)).trans
      ((reg_fixed h logarithm _ (by decide)).trans e4),
      (reg_fixed h setCount _ (by decide)).trans (double_exact head on (by omega)),
      by simpa [subchunks] using (p.fixed c logarithm (by decide) (by decide) (by decide)).fixed c setCount (by decide) (by decide) (by decide)⟩
  have ec : register t 12 = PathBlocks.count k b := count_exact head on (by omega)
  obtain ⟨v,sp⟩ := process_exact R hd low lim hb le ec init
  have z := tail_ink R hd v.points ((reg_fixed h processBlocks _ (by decide)).trans ec)
    ((count_le_size k hb).trans (by omega))
  refine ⟨s.fixed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),?_⟩
  rw [unpack]
  exact ⟨v.tape.pop.fixed c medTail (by decide +kernel) (by decide +kernel) (by decide +kernel),
    Ink.before (z:=logarithm) (by decide) (Ink.before (z:=setCount) (by decide)
      (sp.seq z (fun _ => Iff.rfl)))⟩
end ShortcutRAM.Dense
