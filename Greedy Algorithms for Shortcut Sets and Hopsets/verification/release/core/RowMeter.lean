import BlockMeter
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

noncomputable def nEdges (k : ℕ) := (PathOutput.generate k).output.toFinset.card
theorem initial_credit (k : ℕ) :
    blockCredit (0,k) ≤ 131072*(1210+5200*nEdges k) := by
  apply Nat.mul_le_mul_left
  change (PathOutput.path (height k) 0 k).work ≤ _
  by_cases hk : k = 0
  · subst k
    have h := PathOutput.path_work (height 0) 0 0
    simp only [Nat.mul_zero,Nat.zero_mul] at h
    omega
  have h : (PathOutput.generate k).work ≤ 1200+5200*nEdges k :=
    PathOutput.generate_work_output_linear k
  rw [PathOutput.generate,ite_eq_right hk] at h
  change 8+(PathOutput.heightWithWork k).2+
    (PathOutput.path (PathOutput.heightWithWork k).1 0 k).work+1 ≤ _ at h
  rw [(PathOutput.heightWithWork_spec k).1] at h
  omega

theorem neighbors_cost (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d) :
    time c (consecutive (r 3)) m ≤ 1024+1024*rowLength seedMem c d := by
  have h := space c
  have low := R.lens d hd
  have e : (len (r 3)-1).eval c m = rowLength seedMem c d-1 := by
    rw [evalsub,read_length R hd s,show (1:E).eval c m=1 from h.fits (x:=1) (by omega)]
    exact h.fits (by omega)
  exact simple_loop 4 1 (e.le.trans (Nat.sub_le _ _)) (fun i => emit (r 3) i (i+1))
    (by decide) (by decide) (by decide)

theorem row_exact (R : RangeOK seedMem c) (hd : d < slots seedMem c) (s : staticRow seedMem c m d) :
    (∀ u v : Fin c.n, selectedAt c (act c row m) u v ↔ selectedAt c m u v ∨ oneRow seedMem c d u v) ∧
    time c row m ≤ 1000000000*(1+nEdges (rowLength seedMem c d)) := by
  have st := s.fixed (consecutive (r 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have init := st.fixed blockStart (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ink,cost⟩ := short_scan R hd init (initial_tape R hd st)
  have scan := Ink.before (z:=blockStart) (by decide) ink
  rw [row,seq_act,seq_act,seq_cost,seq_cost]
  constructor
  · intro u v
    rw [scan,neighbors R hd s,oneRow_eq,or_assoc];rfl
  have lower : rowLength seedMem c d-1 ≤ nEdges (rowLength seedMem c d) := PathOutput.generate_card_lower _
  have startCost := flat (k:=1024) c blockStart (act c (consecutive (r 3)) m) (by decide) (by decide)
  have := initial_credit (rowLength seedMem c d)
  have adj := neighbors_cost R hd s
  omega

end ShortcutRAM.Fast
