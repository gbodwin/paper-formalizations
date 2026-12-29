import SpokeScan
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}
open PathOutput (endpoint count_le_size endpoint_even endpoint_odd)

def subchunks (a k b j : ℕ) :=
  ((List.range j).map fun v => (a+PathBlocks.start b v,PathBlocks.size k b v)).filter
    (fun x => decide (2<x.2))
theorem chunk_next (a k b j : ℕ) :
    subchunks a k b (j+1) = subchunks a k b j ++ keepQ BQ (a+PathBlocks.start b j) (PathBlocks.size k b j) := by
  unfold subchunks
  rw [List.range_succ,List.map_append,List.filter_append]
  congr 1
  by_cases e : 2 < PathBlocks.size k b j <;> simp [keepQ,BQ,e]

structure ChunkInv (c : Config) (d i a k b : ℕ) (xs : List Pair) (j : ℕ) (m : Mem) : Prop where
  points : Points c m d (2*j) (endpointsAt a k b)
  reg4 : register m 4=i
  reg10 : register m 10=b
  tape : Tape BQ m i ((a,k)::(xs++subchunks a k b j))

theorem chunk_step (R : RangeOK c) (hd : d < slots c) (low : a+k ≤ Pre.size c d)
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (hb : 0 < b) (le : b ≤ c.n)
    (hj : j < PathBlocks.count k b) (inv : ChunkInv c d i a k b xs j m) :
    let z := setReg c m 11 j
    let t := act c (eachChunk (r 11)) z
    ChunkInv c d i a k b xs (j+1) t ∧ Ink c d z t (arm a k b j) := by
  have h := space c
  have val := low.trans (R.lens d hd)
  have jl := hj.trans_le (count_le_size k hb)
  let z := setReg c m 11 j
  have tape : Tape BQ z i ((a,k)::(xs++subchunks a k b j)) :=
    inv.tape.reg (.inl rfl) c (by decide) (by decide) _
  have r4 : register z 4 = i := (get_other h (by decide) (by decide)).trans inv.reg4
  have p : Info c z a k b j :=
    ⟨header_of tape r4 (by omega) val,(get_other h (by decide) (by decide)).trans inv.reg10,
      set_get h (by decide) (by omega),val,hb,le,hj⟩
  let l := saveA (r 11)
  let r' := saveB (r 11)
  let w := act c r' (act c l z)
  have pt := save_both R hd p (inv.points.reg (by decide) (by decide) (by decide) j) low
  have pw : Info c w a k b j := (p.fixed l (by decide) (by decide) (by decide) (by decide)
    (by decide)).fixed r' (by decide) (by decide) (by decide) (by decide) (by decide)
  have tw := (tape.fixed c l (by decide) (by decide) (by decide)).fixed c r'
    (by decide) (by decide) (by decide)
  have w4 : register w 4=i := (reg_fixed h r' _ (by decide)).trans ((reg_fixed h l _ (by decide)).trans r4)
  have bound : (subchunks a k b j).length ≤ j :=
    List.length_filter_le _ _ |>.trans (by simp)
  have tq := push_child pw tw w4 (by simp only [List.length_cons,List.length_append] at *;omega)
  let q := act c (bp (r 11)) w
  have q4 : register q 4=i := (reg_fixed h _ _ (by decide)).trans w4
  have iq : Info c q a k b j :=
    ⟨header_of tq q4 (by omega) val,(reg_fixed h _ _ (by decide)).trans pw.len,
      (reg_fixed h _ _ (by decide)).trans pw.idx,val,hb,le,hj⟩
  have ptq := pt.fixed (bp (r 11)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [eachChunk];rw [seq_act,seq_act,seq_act]
  refine ⟨⟨ptq.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h (speak (r 11)) _ (by decide)).trans q4,
    (reg_fixed h (speak (r 11)) _ (by decide)).trans iq.len,?_⟩,?_⟩
  · rw [chunk_next,←List.append_assoc]
    exact tq.fixed c _ (by decide) (by decide) (by decide)
  exact Ink.before (z:=l) (by decide) (Ink.before (z:=r') (by decide)
    (Ink.before (z:=bp (r 11)) (by decide) (speak_exact R hd iq ptq.1 low)))

def processBlocks := doFor 11 1 (r 12) eachChunk

theorem process_exact (R : RangeOK c) (hd : d < slots c) (low : a+k ≤ Pre.size c d)
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (hb : 0 < b) (le : b ≤ c.n)
    (reg : register m 12 = PathBlocks.count k b) (init : ChunkInv c d i a k b xs 0 m) :
    ChunkInv c d i a k b xs (PathBlocks.count k b) (act c processBlocks m) ∧
    Ink c d m (act c processBlocks m) (spoke a k b) := by
  have lim' := (count_le_size k hb).trans (Nat.le_trans (Nat.le_add_left _ _) (low.trans (R.lens _ hd)))
  exact ink_loop 11 1 (readR (by decide) reg (by unfold Fits;omega)) (by omega) eachChunk
    (ChunkInv c d i a k b xs) init (arm a k b) (fun _ hj _ inv => chunk_step R hd low lim hb le hj inv)
end ShortcutRAM.Dense
