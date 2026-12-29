import RecursionCost
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

def fields := saveA (r 11) >>ₛ saveB (r 11) >>ₛ bp (r 11)

theorem chunk_cost (info : Info c (act c fields m) a k b j) :
    time c (eachChunk (r 11)) m ≤ 4096+4096*PathBlocks.size k b j := by
  have f := flat (k:=1024) c fields m (by decide) (by decide)
  let body := fun t => emit (r 3) (bc (r 11)) (bc (r 11)+t) >>ₛ
    emit (r 3) (bc (r 11)+t) (bz (r 11)-1)
  have w : time c (speak (r 11)) (act c fields m) ≤ 2048+2048*PathBlocks.size k b j :=
    simple_loop 13 1 info.read.2.2.le body (by decide) (by decide) (by decide)
  have eq : time c (eachChunk (r 11)) m =
      time c fields m + time c (speak (r 11)) (act c fields m)+1 := by
    simp only [fields,eachChunk,seq_cost,seq_act];omega
  rw [eq];omega

theorem process_time (R : RangeOK seedMem c) (hd : d < slots seedMem c) (low : a+k ≤ rowLength seedMem c d)
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (hb : 0 < b) (le : b ≤ c.n)
    (reg : register m 12 = PathBlocks.count k b) (init : ChunkInv seedMem c d i a k b xs 0 m) :
    time c processBlocks m ≤ 16+8200*k := by
  have h := space c
  have small := low.trans (R.lens _ hd)
  have hl := count_le_size k hb
  let W := fun j => 4096+4096*PathBlocks.size k b j
  have step (j : ℕ) (hj : j < PathBlocks.count k b) (t : Mem) (p : ChunkInv seedMem c d i a k b xs j t) :
      let z := setReg c t 11 j
      let u := act c (eachChunk (r 11)) z
      ChunkInv seedMem c d i a k b xs (j+1) u ∧ time c (eachChunk (r 11)) z ≤ W j := by
    obtain ⟨next,_⟩ := chunk_step R hd low lim hb le hj p
    let z := setReg c t 11 j
    let u := act c fields z
    have eq : act c (eachChunk (r 11)) z = act c (speak (r 11)) u := by
      simp only [u,fields,eachChunk,seq_act]
    have q : ChunkInv seedMem c d i a k b xs (j+1) (act c (speak (r 11)) u) := eq ▸ next
    have post := header_of q.tape q.reg4 (by omega) small
    have hd' : Header c u a k := post.move (reg_fixed h _ _ (by decide)).symm
      (fun j => (frame c (speak (r 11)) u (by decide) j).symm)
      (fun j => (frame c (speak (r 11)) u (by decide) j).symm)
    have reg11 : register u 11 = j :=
      (reg_fixed h fields _ (by decide)).trans (set_get h (by decide) (by omega))
    have reg10 : register u 10 = b :=
      (reg_fixed h fields _ (by decide)).trans ((get_other h (by decide) (by decide)).trans p.reg10)
    exact ⟨next,chunk_cost ⟨hd',reg10,reg11,small,hb,le,hj⟩⟩
  have cst := (bounded_time 11 1 (readR (c:=c) (by decide) reg (by unfold Fits;omega))
    (by omega) eachChunk (ChunkInv seedMem c d i a k b xs) init W step).2
  have sum : (∑ j ∈ Finset.range (PathBlocks.count k b), W j) =
      PathBlocks.count k b * 4096+4096*k := by
    simp only [W,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ← Finset.mul_sum,sizes_sum k hb,Nat.cast_id]
  rw [sum,show (r 12).work=4 from rfl] at cst
  apply cst.trans;omega

theorem set_count (hd : Header c m a k) (eq : register m 10=b)
    (small : k ≤ c.n) (hb : 0 < b) (le : b ≤ c.n) :
    register (act c setCount m) 12 = PathBlocks.count k b := by
  have h := space c
  have e := readR (c:=c) (by decide) eq (by unfold Fits;omega)
  have v : ((bk+r 10-1)/r 10).eval c m = PathBlocks.count k b := by
    change word c ((bk+r 10-1).eval c _ / (r 10).eval c _) = _
    rw [evalsub,evaladd,hd.2,e,h.fits (x:=k+b) (by omega),
      show (1:E).eval c m=1 from rfl,h.fits (x:=k+b-1) (by omega),
      PathBlocks.count,Nat.ceilDiv_eq_add_pred_div]
    exact h.fits ((Nat.div_le_self _ _).trans (by omega))
  have := count_le_size k hb
  rw [setCount,put_act h (by decide),v]
  exact set_get h (by decide) (by omega)
end ShortcutRAM.Fast
