import Spanning.PortMachine

namespace Spanning.Memory
open Sampling Sampling.Machine Random
variable {n k : ℕ}

theorem unique_index (ok : Fin k → Bool) {i j : Option (Fin k)}
    (p : FirstSpec ok k i) (q : FirstSpec ok k j) : i = j := by
  cases i <;> cases j <;> simp only [FirstSpec] at *
  · exact False.elim (p _ q.1 q.2.1)
  · exact False.elim (q _ p.1 p.2.1)
  · exact congrArg some (le_antisymm (p.2.2 _ q.1 q.2.1) (q.2.2 _ p.1 p.2.1))

theorem inspect_cons (ok : Fin (k+1) → Bool) :
    inspect ok (k+1) =
      if ok 0 then some 0 else (inspect (fun i : Fin k => ok i.succ) k).map Fin.succ := by
  apply unique_index ok (inspect_spec ok _ le_rfl)
  split
  · rename_i h
    exact ⟨Nat.succ_pos _,h,fun i _ _ => Fin.zero_le i⟩
  · rename_i no
    have a := inspect_spec (fun i : Fin k => ok i.succ) k le_rfl
    cases eq : inspect (fun i : Fin k => ok i.succ) k with
    | none =>
      rw [eq,FirstSpec] at a
      intro i _
      cases i using Fin.cases with
      | zero => exact no
      | succ j => exact a j j.isLt
    | some i =>
      rw [eq,FirstSpec] at a
      refine ⟨i.succ.isLt,a.2.1,?_⟩
      intro j _ hj
      cases j using Fin.cases with
      | zero => exact False.elim (no hj)
      | succ j => exact Fin.succ_le_succ_iff.mpr (a.2.2 j j.isLt hj)

abbrev hit (m : Machine n) (b : ℕ) (e : Edge n) :=
  useful m.store.table m.store.names b e

theorem scan_cons (m : Machine n) (b : ℕ) (e : Edge n) (w : Fin k → Edge n) :
    m.scanTape b (Lottery.push e w) = if hit m b e then some e else m.scanTape b w := by
  rw [scanTape,inspect_cons,scanTape]
  simp only [Lottery.push,Fin.cons_zero,Fin.cons_succ,hit]
  simp only [apply_ite (Option.map (Fin.cons e w)),Option.map_map,
    Option.map_some,Fin.cons_zero,Function.comp_def,Fin.cons_succ]

end Spanning.Memory
