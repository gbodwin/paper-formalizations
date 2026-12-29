import Spanning.Draw
import Spanning.HeapOracle

/-! Random integer machine. The live branches inspect header mass,
packed rows, input list entries and component counts. -/
namespace Spanning.Random
open Sampling Sampling.Machine State

structure Result (n : ℕ) where
  code : RAM.Local n
  draws : ℕ
  changes : ℕ

variable {n : ℕ} {I : Input n} {M : Machine n} {z : RunState (Vertex n)}
  {K : Type} [Field K] [LinearOrder K]

def finish (H : RAM.Heap) (M : Machine n) (d u : ℕ) : Code (Result n) :=
  .stop (some ⟨⟨H,M.store.names⟩,d,u⟩)

def execute (I : Input n) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Machine n → RAM.Heap → ℕ → ℕ → ℕ → Code (Result n)
| 0, _, m, H, d, u, _ => finish H m d u
| fuel+1, b, m, H, d, u, t =>
  if b < L then
    if 0 < m.massAt L then
      batch I m b L (lengthAt R j b) (fun w =>
        let e := scanTape m b w
        let y := transition m I o b e
        execute I o L R j fuel (if e.isSome then b else b+1) y.1
          (RAM.update H e) (d+lengthAt R j b) (u+y.2)) t
    else execute I o L R j fuel (b+1) (m.reindex I o b) H d (u+2*n) t
  else finish H m d u

open Classical in
noncomputable def loss (I : Input n) (ε : K) (D U B : ℕ) : Option (Result n) → ℚ
| none => 1
| some x => if ¬RAM.good I ε D U B x.code x.draws x.changes then 1 else 0

theorem take_level (z : RunState (Vertex n)) (e : Option (Edge n)) :
    (take z e).b = if e.isSome then z.b else z.b+1 := by
  cases e <;> rfl

theorem execute_law (o : Order n) (L R j : ℕ) (large : n ≤ 2^L)
    (ε : K) (D U B fuel : ℕ) (v : Machine.Valid M I z.cur z.b)
    (H : RAM.Heap) (d u t : ℕ) :
    Program.ideal (loss I ε D U B) (execute I o L R j fuel z.b M H d u t) =
    RAM.failure I o L R j large ε D U B fuel z M v H d u t := by
  induction fuel generalizing z M H d u t with
  | zero => rfl
  | succ k ih =>
    rw [execute,RAM.failure]
    by_cases lt : z.b < L
    · rw [ite_eq_left lt,dite_eq_left lt]
      by_cases live : (State.pool I.graph z.cur z.b).Nonempty
      · rw [ite_eq_left ((v.nonempty large).mpr live),dite_eq_left live]
        apply batch_law v large live _ rfl
        intro w hw t'
        have valid : ∀ i, w i ∈ I.graph :=
          fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        rw [scanTape_eq M z.b w valid,← take_level z]
        exact ih (v.next_ok o lt w) _ _ _ t'
      · rw [ite_eq_right (mt (v.nonempty large).mp live),dite_eq_right live]
        exact ih (z := advance z) (v.rebuild o) H d (u+2*n) t
    · rw [ite_eq_right lt,dite_eq_right lt]
      rfl

end Spanning.Random
