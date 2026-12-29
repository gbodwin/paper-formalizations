import Spanning.SingleExact

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L} {s : State (Vertex n)}

def ValidOutput (E : Finset (Edge n)) (L : ℕ) (p : Option (Edge n) × ℕ) : Prop :=
  p.2 ≤ 19000000*L^3 ∧ ∃ e ∈ E, p.1 = some e

open Classical in
theorem fast_uniform (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (v : Machine.Valid M I s b)
    (live : (State.pool I.graph s b).Nonempty) :
    let E := State.pool I.graph s b
    let j := 128*L
    (univ.filter fun x : Coins j L => ¬ValidOutput E L (run B a I b j x)).card * n^100 ≤
      Fintype.card (Coins j L) := by
  classical
  intro E j
  let g := fun y : Option (Edge n) => if ∃ e ∈ E, y = some e then (0:ℚ) else 1
  have nn : ∀ y, 0 ≤ g y := by intro y;unfold g;split <;> norm_num
  have bad : g none = 1 := by simp [g]
  obtain ⟨_,steps,law⟩ := one_sample h z stage r m v live
  have c : (∑ e ∈ E, g (some e)) = 0 :=
    sum_eq_zero (fun e he => ite_eq_left (show ∃ x ∈ E, some e = some x from ⟨e,he,rfl⟩))
  refine Random.fraction _ (fun x => g (run B a I b j x).1) _ ?_ ?_
  · have bound : average (fun x : Coins j L => g (run B a I b j x).1) ≤
        (∑ e ∈ E, g (some e))/E.card + 1/(n:ℚ)^100 := law g nn bad
    rw [c,zero_div,zero_add] at bound
    have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n from Nat.lt_trans (by decide : 0 < 1) h.nLarge)
    rw [Nat.cast_pow]
    exact (le_div_iff₀ (by positivity : (0:ℚ) < (n:ℚ)^100)).mp bound
  · intro x
    split
    next no =>
      have t : ¬∃ e ∈ E, (run B a I b j x).1 = some e := fun u => no ⟨steps x,u⟩
      exact (ite_eq_right t).symm.le
    next => exact nn _

end Spanning.Memory.Single
