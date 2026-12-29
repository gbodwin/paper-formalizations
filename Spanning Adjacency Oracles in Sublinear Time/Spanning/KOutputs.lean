import Spanning.KExecute

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds Finset
variable {n L R f m d : ℕ} {A : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {s : State (Vertex n)} {M : Machine n} {p : Op L A} {P : A → Prop}

def Op.outputs (P : A → Prop) : Op L A → Prop
  | .fail => True
  | .finish x => P x
  | .pay _ q => q.outputs P
  | .flip g => ∀ x, (g x).outputs P

theorem execute_output (h : p.outputs P) (z : BlockTape L d) {x : A}
    (ok : (p.execute z).val = some x) : P x := by
  induction p generalizing d with
  | finish a =>
    cases Option.some.inj ok
    exact h
  | fail => contradiction
  | pay _ _ ih => exact ih h z ok
  | flip g ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Op.outputs] at h
      exact ih (z 0) (h _) (fun i : Fin d => z i.succ) ok

theorem collect_outputs (h : Limits n L R) (yes : a.b < L)
    (z : Built I o a.b f a.cells a.heap M s) {next : (Fin m → Edge n) → Op L A}
    (tail : ∀ w ∈ tapes (State.pool I.graph s a.b) m, (next w).outputs P) :
    (collect a o.base I m next).outputs P := by
  induction m with
  | zero =>
    rw [collect]
    exact tail _ (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i)
  | succ m ih =>
    rw [collect,Op.outputs]
    intro x
    dsimp only
    rw [Op.outputs]
    cases eq : (sample a o.base I x).1 with
    | none => trivial
    | some e =>
      apply ih
      intro w hw
      exact tail _ (Lottery.in_tape.mpr ⟨sampled h yes z x eq,hw⟩)

end Spanning.CertRead
