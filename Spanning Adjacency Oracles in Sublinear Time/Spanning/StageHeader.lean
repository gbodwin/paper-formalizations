import Spanning.StageStart
import Spanning.StageStats
import Spanning.StageFlags
import Spanning.TotalStartup

namespace Spanning.Stage.Start
open Memory.CPU Multi Color Finset
variable {n : ℕ}

structure Data (n : ℕ) where
  d : Vertex n → ℕ
  mass : ℕ
  cutoff : ℕ
  bits : ℕ → Bool

/-- Logical view of the flags. They need no materialized set. -/
def readHeader (a : Data n) : Header n :=
  ⟨a.d,a.mass,a.cutoff,univ.filter (fun i => a.bits i.val)⟩

/-- A cached degree reply costs the degree probe, its store and
three loop-control operations. The initial flag contents are arbitrary. -/
def run (I : Input n) (m : Mode) (old : ℕ → Bool) : Memory.CPU.Task (Data n) := do
  let p := (cache n).run I
  let d ← (⟨p.1,5*p.2+1⟩ : Memory.CPU.Task (Vertex n → ℕ))
  let s ← stats d (List.finRange n)
  let b ← count n m n
  let small ← lt b s.2
  let selectMin ← test small
  let l ← doubleLoop n n 0 1
  let j ← add (l.getD 0) 1
  let h ← flags d b old j
  pure ⟨d,s.1,if selectMin then s.2 else b,h.2⟩

theorem width_run (n : ℕ) :
    (doubleLoop n n 0 1).val = some (Nat.clog 2 n) ∧
    (doubleLoop n n 0 1).steps ≤ 7*Nat.clog 2 n+2 := by
  have hn : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact ⟨(double_correct ..).1.trans ((Random.width_eq ..).1.trans (ite_eq_left hn)),
    by simpa using Total.exact_width n n 0 (by omega)⟩

theorem flags_read (I : Input n) (b : ℕ) (old : ℕ → Bool) :
    (univ.filter fun i : Positions n =>
      (flags I.degree b old (Nat.clog 2 n+1)).val.2 i.val = true) = occupied I.graph b := by
  ext i
  have h : i.val < Nat.clog 2 n+1 := by simpa only [Vertex,Fintype.card_fin] using i.isLt
  simp only [occupied,mem_filter,(flags_spec I.degree b _ old).2.2 i.val h,
    level,scales,Scan.degree_match]

theorem run_matches (I : Input n) (hn : 2 ≤ n) (m : Mode) (old : ℕ → Bool) :
    readHeader (run I m old).val = (setup I hn m).val := by
  rw [(setup_ok I hn m).1]
  have d : I.degree = deg I.graph := funext fun v => (Scan.degree_match I v).symm
  simp only [run,readHeader,seq_val,ret_val,cache_run,(stats_run I hn).2,
    (count_run hn m).1,(width_run n).1,Option.getD_some,lt,test,add,decide_eq_true_eq,
    flags_read,delta]
  rw [d]
  split
  · rename_i h
    rw [max_eq_right h.le]
  · rename_i h
    rw [max_eq_left (le_of_not_gt h)]

theorem run_time (I : Input n) (m : Mode) (old : ℕ → Bool) :
    (run I m old).steps ≤ setupFee n := by
  have time := (width_run n).2
  have st := (stats_scan I.degree _ (List.nodup_finRange n)).1
  rw [List.length_finRange] at st
  simp only [run,seq_steps,ret_steps,cache_run,st,lt,test,add,(count_prefix n m n).2,
    (width_run n).1,Option.getD_some,(flags_spec ..).1,setupFee]
  nlinarith

end Spanning.Stage.Start
