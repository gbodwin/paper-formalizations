import Spanning.SingleSupport

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {o : Order n}
  {H : RAM.Heap} {C : Cells n L} {s : State (Vertex n)}

structure Ready (I : Input n) (o : Order n) (b f : ℕ) (C : Cells n L)
    (H : RAM.Heap) (M : Machine n) (s : State (Vertex n)) : Prop where
  safe : Safe (Register.view o.base C) H b L f
  model : Models (Register.view o.base C) M.store
  valid : Machine.Valid M I s b
  fuel : s.roots.card + (L-b) ≤ f

theorem first_ready (h : Limits n L R) (I : Input n) (o : Order n) :
    Ready I o 0 (n+L) (refillCells L (blank o.base) I.degree o 0)
      RAM.nilHeap (Machine.init I o) State.start := by
  have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  have tag : Tags L (blank o.base) := fun _ => small L
  have eq : Register.view o.base (refillCells L (blank o.base) I.degree o 0) =
      startLive o I.degree := by
    rw [refill_view h tag I o (Nat.zero_le _),Register.start_eq h]
    exact (rebuild_spec _ _ _ _ d h.nLarge).1
  constructor
  · rw [eq]; exact first_cells h.nLarge I o L
  · rw [eq]; exact startLive_ok o I
  · exact initial_ok I o
  · have t : (State.start : State (Vertex n)).roots.card ≤ n := by
      simpa [Vertex] using card_le_univ (State.start : State (Vertex n)).roots
    exact Nat.add_le_add t le_rfl

theorem Ready.next (z : Ready I o b (f+1) C H M s) (h : Limits n L R)
    (stage : b < L) {e : Edge n} (ok : e ∈ State.successes I.graph s b) :
    let t := changeCells C I.degree o b H (some e)
    Ready I o b f t.val.1 t.val.2 (M.step I b e).1 (s.merge e) := by
  obtain ⟨p,q,r,_⟩ := per_step h o C z.safe stage z.model z.valid ok
  refine ⟨p,q,r,?_⟩
  have x := State.decrease s e (mem_filter.mp ok).2.1
  have y := z.fuel
  omega

theorem Ready.advance (z : Ready I o b (f+1) C H M s) (h : Limits n L R)
    (stage : b < L) :
    Ready I o (b+1) f (refillCells L (Register.view o.base C) I.degree o (b+1))
      H (M.reindex I o b) s := by
  let a := Register.view o.base C
  have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  have tag : Tags L a := fun x => ((fields z.safe (space h)).2.2.2 x).2
  have eq : Register.view o.base (refillCells L a I.degree o (b+1)) =
      refill a o.base I.degree (b+1) o.listed := by
    rw [refill_view h tag I o stage,resetSlots_eq h tag I o stage]
    exact (rebuild_spec _ _ _ _ d h.nLarge).1
  constructor
  · rw [eq]
    exact next_cells z.safe (refill_cells z.safe.live h.nLarge I _ o) z.safe.heap stage
      (Nat.le_add_right ..) (Nat.le_add_right ..)
  · rw [eq];exact refill_ok z.model ..
  · exact z.valid.rebuild o
  · have y := z.fuel;omega

theorem moves_length {es : List (Edge n)} (p : Moves I b s es) : es.length ≤ s.roots.card := by
  induction es generalizing s with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [Moves] at p
    rw [List.length_cons]
    exact (ih p.2).trans_lt (State.decrease s e (mem_filter.mp p.1).2.1)

end Spanning.Memory.Single
