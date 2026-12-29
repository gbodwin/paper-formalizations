import Spanning.PrimitiveCost
import Spanning.Draw

namespace Spanning.Random
open Sampling Sampling.Machine Finset
variable {n b L i : ℕ} {I : Input n} {M : Machine n} {s : State (Vertex n)}
  {A : Type} {d : ℕ}

theorem row_budget (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (hi : i ∈ indices (vertices s b) I.degree)
    {next : Edge n → Code A} {again restart : Code A}
    (y : ∀ e ∈ State.pool I.graph s b, Program.budget (L+L) (next e) d)
    (a : Program.budget (L+L) again (d+2))
    (z : Program.budget (L+L) restart d) :
    Program.budget (L+L) (row I M b i next again restart) (d+4) := by
  let p := M.store.index i
  have sm := small_power n L large
  have cap : p.count ≤ 2^(L+L) := by
    unfold p
    rw [(v.data.group i).size]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact sm)
  have lt := bin_lt large hi
  have t : 2^(i+1) ≤ 2^(L+L) := Nat.pow_le_pow_right (by decide) (by omega)
  apply pick_budget cap
  intro j hj
  let x := p.slot j
  have hx : x ∈ vertices s b := (mem_group.mp ((v.data.group i).read j hj).1).1
  apply pick_budget t
  intro k _
  split
  · apply pick_budget ((I.degree_small x).le.trans sm)
    intro u hu
    have he := (mem_filter.mp (incident_mem I hx hu)).1
    exact correction_budget v (by omega) he (y _ he) z
  · exact a

theorem budget_mono {P : Program A} {w k l : ℕ} (b : Program.budget w P k) (le : k ≤ l) :
    Program.budget w P l := by
  induction P generalizing k l with
  | stop x => trivial
  | ask m h next ih =>
    cases k with
    | zero => exact False.elim b
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        rw [Program.budget] at b ⊢
        exact ⟨b.1,fun i hi => ih i (b.2 i hi) (by omega)⟩

theorem draw_budget (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    {next : Edge n → ℕ → Code A}
    (h : ∀ e ∈ State.pool I.graph s b, ∀ t, Program.budget (L+L) (next e t) (5*t+1))
    (t : ℕ) : Program.budget (L+L) (draw I M b L next t) (5*t+1) := by
  apply fresh_budget v large
  induction t with
  | zero => exact fun _ _ => trivial
  | succ t ih =>
    intro i hi
    rw [runAt,show 5*(t+1) = (5*t+1)+4 by omega]
    apply row_budget v large hi (fun e he => h e he t)
    · exact budget_mono (ih i hi) (by omega)
    · exact fresh_budget v large ih

theorem batch_budget (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (k : ℕ) {next : (Fin k → Edge n) → ℕ → Code A}
    (h : ∀ w ∈ tapes (State.pool I.graph s b) k, ∀ t, Program.budget (L+L) (next w t) (5*t+1))
    (t : ℕ) : Program.budget (L+L) (batch I M b L k next t) (5*t+1) := by
  induction k generalizing t with
  | zero => exact h Fin.elim0 (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i) t
  | succ k ih =>
    rw [batch]
    apply draw_budget v large
    intro e he t'
    exact ih (fun w hw => h _ (Lottery.in_tape.mpr ⟨he,hw⟩)) t'

end Spanning.Random
