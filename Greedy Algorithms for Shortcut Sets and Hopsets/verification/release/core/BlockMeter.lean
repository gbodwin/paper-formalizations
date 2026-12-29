import ChunkMeter
set_option maxHeartbeats 1600000
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

def job := quickLog >>ₛ setCount >>ₛ processBlocks >>ₛ tailCmd
def shortScan := doFor 4 1 (len (r 3)) fun j => guard (j <ₛ r 5) job
def row := consecutive (r 3) >>ₛ blockStart >>ₛ shortScan

theorem job_exact (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d)
    (e4 : register m 4=i) (p : ShortcutRAM.Dense.Tape BQ m i ((a,k)::xs))
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (low : a+k ≤ rowLength seedMem c d) (on : 2 < k) :
    let z := act c job m
    staticRow seedMem c z d ∧ ShortcutRAM.Dense.Tape BQ z (i+1)
      (xs++((block c.n).children (a,k)).filter (block c.n).active) ∧
      Ink seedMem c d m z ((block c.n).localEdge (a,k)) ∧
      time c job m + pool blockCredit ((block c.n).children (a,k)) ≤ blockCredit (a,k) := by
  have h := space c
  let b := Nat.clog 2 k
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have val := low.trans (R.lens d hd)
  have le : b ≤ c.n := (clog_lt_input on).le.trans (by omega)
  have head := header_of p e4 (by omega) val
  obtain ⟨e10,clog⟩ := quick_log_exact head on (by omega)
  let t := act c setCount (act c quickLog m)
  have init : ChunkInv seedMem c d i a k b xs 0 t := by
    have st := (s.fixed quickLog (by decide) (by decide) (by decide) (by decide) (by decide)).fixed
      setCount (by decide) (by decide) (by decide) (by decide) (by decide)
    have q := (p.fixed c quickLog (by decide) (by decide) (by decide)).fixed c setCount
      (by decide) (by decide) (by decide)
    exact ⟨⟨st,by simp⟩,(reg_fixed h setCount _ (by decide)).trans
      ((reg_fixed h quickLog _ (by decide)).trans e4),
      (reg_fixed h setCount _ (by decide)).trans e10,by simpa [subchunks] using q⟩
  have ec : register t 12 = PathBlocks.count k b :=
    set_count (head.fixed quickLog (by decide) (by decide) (by decide)) e10 (by omega) hb le
  obtain ⟨v,sp⟩ := process_exact R hd low lim hb le ec init
  have bound := count_le_size k hb
  obtain ⟨z,ctail⟩ := tail_exact R hd v.points ((reg_fixed h processBlocks _ (by decide)).trans ec)
    (bound.trans (by omega))
  refine ⟨s.fixed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),?_⟩
  rw [job,seq_act,seq_act,seq_act]
  refine ⟨v.tape.pop.fixed c tailCmd (by decide +kernel) (by decide +kernel) (by decide +kernel),
    Ink.before (z:=quickLog) (by decide) (Ink.before (z:=setCount) (by decide)
      (sp.seq z (fun _ => Iff.rfl))),?_⟩
  have set := flat (k:=256) c setCount (act c quickLog m) (by decide) (by decide)
  have cp := process_time R hd low lim hb le ec init
  have price := median_payment k on
  have total := split_credit a k c.n on
  rw [seq_cost,seq_cost,seq_cost]
  dsimp only [t,b] at cp ctail bound
  omega

theorem read_length (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d) :
    (len (r 3)).eval c m = rowLength seedMem c d := by
  rw [len,E.eval,small (space c) (hd.trans_le R.width) (by decide) s.2,s.1.2 11 (by decide)]
  rfl

theorem short_scan (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d)
    (p : ShortcutRAM.Dense.Tape BQ m 0 ((block c.n).keep (0,rowLength seedMem c d))) :
    Ink seedMem c d m (act c shortScan m) (pending c.n (rowLength seedMem c d)) ∧
      time c shortScan m ≤ 14+24*rowLength seedMem c d+blockCredit (0,rowLength seedMem c d) := by
  have low := R.lens d hd
  have law := block_law _ _ low (0,0) (by simp [adjacent])
  apply clip (.inl rfl) law 4 1 (by decide) (by decide) (read_length R hd s)
    (by omega) (by omega) low (fun _ => job) (fun t => staticRow seedMem c t d) s
    (fun _ p _ => p.reg (by decide) (by decide) (by decide) _) p (Nat.sub_le _ _) blockCredit
  rintro i t ⟨a,k⟩ ys s reg b hi low on
  exact job_exact R hd s reg b hi low (of_decide_eq_true on)
end ShortcutRAM.Fast
