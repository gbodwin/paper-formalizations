import Port
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

structure Matches (c : Config) (z : Port) (run : Result) : Prop where
  eq : z.ram = run.1
  exactOut : Tracks c z.ram z.out
  bound : z.cost ≤ 9*run.2

theorem observe_run (c : Config) (p : Cmd) (ok : writesOnes p)
    (out : List ℕ) (h : Tracks c m out) :
    Matches c (execute c p m out) (p.run c m) := by
  induction p generalizing m out with
  | store b i x =>
    rw [execute,Cmd.run]
    exact ⟨rfl,h.write b i x ok,by dsimp;omega⟩
  | seq p q hp hq =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    have a := hp l out h
    have b := hq r _ a.exactOut
    rw [execute,Cmd.run]
    rw [←a.eq]
    exact ⟨b.eq,b.exactOut,by dsimp only;have := a.bound;have := b.bound;omega⟩
  | guard e p ih =>
    rw [execute,Cmd.run]
    split
    · exact ⟨rfl,h,by dsimp;omega⟩
    have z := ih ok out h
    exact ⟨z.eq,z.exactOut,by dsimp only;have := z.bound;omega⟩
  | loop r f e p ih =>
    have step (k : ℕ) : Matches c (iter c r (execute c p) m out k) (times c r (p.run c) m k) := by
      induction k with
      | zero => exact ⟨rfl,h,by change 1 ≤ 9*1;decide⟩
      | succ j prev =>
        have b := ih ok _ (prev.exactOut.other (b:=0) (by decide) r j)
        rw [iter,times]
        rw [←prev.eq]
        exact ⟨b.eq,b.exactOut,by dsimp only;have := prev.bound;have := b.bound;omega⟩
    have z := step (min (f*(c.n+1)) (e.eval c m))
    rw [execute,Cmd.run]
    exact ⟨z.eq,z.exactOut,by dsimp only;have := z.bound;omega⟩

end ShortcutRAM.Fast
