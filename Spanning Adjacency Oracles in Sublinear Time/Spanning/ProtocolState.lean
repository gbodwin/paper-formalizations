import Spanning.SupportBatch
import Spanning.TotalReader

namespace Spanning.Random
open Sampling Sampling.Machine State Finset
variable {n : ℕ} {I : Input n} {z : RunState (Vertex n)} {M : Machine n}
  {H : RAM.Heap}

def represents (I : Input n) (x : Result n) :=
  ∃ s, State.Built I.graph s ∧ ∀ u w, RAM.answer x.code u w = strong s u w

open Classical in
noncomputable def unsupported (I : Input n) : Option (Result n) → ℚ
| none => 0
| some x => if represents I x then 0 else 1

theorem stop_legal {s : State (Vertex n)} {b : ℕ}
    (v : Machine.Valid M I s b) (h : State.Built I.graph s)
    (a : RAM.denotes H H.top M.bits (height n)) (d u : ℕ) :
    Program.ideal (unsupported I) (finish H M d u) = 0 := by
  change unsupported I (some ⟨⟨H,M.store.names⟩,d,u⟩) = 0
  rw [unsupported]
  apply ite_eq_left
  refine ⟨s,h,fun i k => ?_⟩
  change RAM.answer ⟨H,M.store.names⟩ i k = _
  rw [RAM.answer_eq,RAM.promised_eq a]
  exact (v.decode.answer i k).1

theorem state_after {r : ℕ} (v : Machine.Valid M I z.cur z.b)
    (h : State.Built I.graph z.cur) (w : Fin r → Edge n) :
    State.Built I.graph (take z (first (tests I M z.b) w)).cur := by
  rw [v.test_eq]
  cases e : first (successes I.graph z.cur z.b) w with
  | none => exact h
  | some u =>
    obtain ⟨g,neq,_⟩ := mem_filter.mp (first_some e)
    exact State.Built.add h g neq

theorem execute_supported (o : Order n) (L R j fuel : ℕ) (large : n ≤ 2^L)
    (v : Machine.Valid M I z.cur z.b) (h : State.Built I.graph z.cur)
    (a : RAM.denotes H H.top M.bits (height n)) (d u t : ℕ) :
    Program.ideal (unsupported I) (execute I o L R j fuel z.b M H d u t) = 0 := by
  induction fuel generalizing z M H d u t with
  | zero => exact stop_legal v h a d u
  | succ k ih =>
    rw [execute]
    by_cases lt : z.b < L
    · rw [ite_eq_left lt]
      by_cases live : (State.pool I.graph z.cur z.b).Nonempty
      · rw [ite_eq_left ((v.nonempty large).mpr live)]
        apply zero_on_batch v large live _ rfl
        intro w hw t'
        have valid : ∀ i, w i ∈ I.graph :=
          fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        rw [scanTape_eq M z.b w valid,← take_level z]
        exact ih (v.next_ok o lt w) (state_after v h w) (RAM.update_ok a I o z.b _) _ _ _
      · rw [ite_eq_right (mt (v.nonempty large).mp live)]
        exact ih (z := advance z) (v.rebuild o) h a _ _ _
    · rw [ite_eq_right lt]
      exact stop_legal v h a d u

theorem protocol_represents (hn : 2 ≤ n) (L R : ℕ) (large : n ≤ 2^L)
    (a : Port.Tape n L R) {x : Result n} (out : ((Port.protocol hn L R a).run I).1 = some x) :
    represents I x := by
  rw [Port.protocol_eq] at out
  have ok : ∀ y, 0 ≤ unsupported I y := by
    intro y
    cases y with
    | none => exact le_rfl
    | some u => rw [unsupported]; split <;> norm_num
  have p := support ok _ (execute_supported _ L R (L*99) (n+L) large
    (z := initial) (initial_ok I (Port.canonical hn)) State.Built.init (RAM.nil_ok _)
    0 (2*n) (verticesTried n L R)).le a out
  rw [unsupported] at p
  split at p
  · assumption
  · norm_num at p

end Spanning.Random
