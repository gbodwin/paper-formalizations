import MedRead
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
variable {p : ℕ → ℕ}

def MedJob (c : Config) (d l : ℕ) (p : ℕ → ℕ) (i a k : ℕ) (xs : List Pair) (m : Mem) :=
  Points c m d l p ∧ register m 7 = i ∧ Tape MQ m i ((a,k)::xs)

theorem left_ink (R : RangeOK c) (hd : d < slots c) (hl : l ≤ 2*c.n) (hi : i ≤ 2*c.n)
    (low : a+k ≤ l) (active : 1 < k) (job : MedJob c d l p i a k xs m) :
    MedJob c d l p i a k xs (act c (leftFan (r 7)) m) ∧
    Ink c d m (act c (leftFan (r 7)) m) (fun e => ∃ j < k/2, putEdge (p (a+j)) (p (a+k/2)) e) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 hi (by omega)
  let body := fun j : E => emit (r 3) (point (ma (r 7)+j)) (point (mp (r 7)))
  apply ink_loop 8 2 v.half (by omega) body (fun _ => MedJob c d l p i a k xs) job
    (fun j => putEdge (p (a+j)) (p (a+k/2)))
  intro j hj t q
  let z := setReg c t 8 j
  have pts : Points c z d l p := q.1.reg (by decide) (by decide) (by decide) _
  have reg : register z 7=i := (get_other h (by decide) (by decide)).trans q.2.1
  have tape : Tape MQ z i ((a,k)::xs) := q.2.2.reg (.inr rfl) c (by decide) (by decide) _
  have w := med_read (c:=c) tape reg hi (by omega)
  have idx : (r 8).eval c z = j :=
    readR (by decide) (set_get h (by decide) (by omega)) (by unfold Fits;omega)
  have u : (ma (r 7)+r 8).eval c z = a+j := by
    rw [evaladd,w.off,idx];exact h.fits (by omega)
  refine ⟨⟨pts.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h _ _ (by decide)).trans reg,tape.fixed c _ (by decide) (by decide) (by decide)⟩,?_⟩
  exact ink_emit R hd pts.1 (pts.2 (a+j) (by omega)).2 (pts.2 (a+k/2) (by omega)).2
    (pts.read R hd u (by omega)) (pts.read R hd w.pivot (by omega))

theorem right_ink (R : RangeOK c) (hd : d < slots c) (hl : l ≤ 2*c.n) (hi : i ≤ 2*c.n)
    (low : a+k ≤ l) (active : 1 < k) (job : MedJob c d l p i a k xs m) :
    MedJob c d l p i a k xs (act c (rightFan (r 7)) m) ∧
    Ink c d m (act c (rightFan (r 7)) m) (fun e => ∃ j < k-k/2-1, putEdge (p (a+k/2)) (p (a+k/2+1+j)) e) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 hi (by omega)
  let body := fun j : E => emit (r 3) (point (mp (r 7))) (point (mp (r 7)+1+j))
  apply ink_loop 8 2 v.rest (by omega) body (fun _ => MedJob c d l p i a k xs) job
    (fun j => putEdge (p (a+k/2)) (p (a+k/2+1+j)))
  intro j hj t q
  let z := setReg c t 8 j
  have pts : Points c z d l p := q.1.reg (by decide) (by decide) (by decide) _
  have reg : register z 7=i := (get_other h (by decide) (by decide)).trans q.2.1
  have tape : Tape MQ z i ((a,k)::xs) := q.2.2.reg (.inr rfl) c (by decide) (by decide) _
  have w := med_read (c:=c) tape reg hi (by omega)
  have idx : (r 8).eval c z = j :=
    readR (by decide) (set_get h (by decide) (by omega)) (by unfold Fits;omega)
  have u : (mp (r 7)+1+r 8).eval c z = a+k/2+1+j := by
    rw [evaladd,w.next,idx];exact h.fits (by omega)
  refine ⟨⟨pts.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h _ _ (by decide)).trans reg,tape.fixed c _ (by decide) (by decide) (by decide)⟩,?_⟩
  exact ink_emit R hd pts.1 (pts.2 (a+k/2) (by omega)).2 (pts.2 (a+k/2+1+j) (by omega)).2
    (pts.read R hd w.pivot (by omega)) (pts.read R hd u (by omega))


end ShortcutRAM.Dense
