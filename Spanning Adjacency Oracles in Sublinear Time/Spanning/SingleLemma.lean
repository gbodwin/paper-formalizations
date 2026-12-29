import Spanning.SingleReady

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {o : Order n}
  {H : RAM.Heap} {C : Cells n L} {s : State (Vertex n)}

open Classical in
/-- Sampling at any reached bucket, with exact law defined by increasing
finite-prefix events. The update bound includes arbitrary legal merges
up to departure. The cost of the initial scan is given by build_time. -/
theorem lemma_2_1 (h : Limits n L R) (z : Ready I o b f C H M s) (stage : b < L) :
    let E := State.pool I.graph s b
    let a := Register.view o.base C
    (∀ es, Moves I b s es → changes I o b C H es ≤ n*((L+L+13)*(12*L+32))) ∧
    (E.Nonempty →
      (∀ x e, Emits C.rows a I b x e →
        e ∈ E ∧ ∀ g, Emits C.rows a I b x g → e = g) ∧
      (∀ x j k, j ≤ k → ∀ e, stageOut C.rows a I b j (read x j (depth j)) = some e →
        stageOut C.rows a I b k (read x k (depth k)) = some e) ∧
      (∀ S : Finset (Edge n), ∀ k : ℕ, 0 < k → ∀ j, 42*k ≤ j →
        let p := ((E ∩ S).card : ℚ)/E.card
        p-1/(k:ℚ) ≤ prob C.rows a I b j S ∧ prob C.rows a I b j S ≤ p+1/(k:ℚ)) ∧
      (univ.filter fun x : Coins (128*L) L =>
        ¬ValidOutput E L (run C.rows a I b (128*L) x)).card * n^100 ≤
          Fintype.card (Coins (128*L) L)) := by
  intro E a
  constructor
  · intro es ok
    have bound := (moves_length ok).trans (le_trans (Nat.le_add_right ..) z.fuel)
    apply (all_changes h o C z.safe stage z.model z.valid es ok bound).trans
    have ht : height n = L+L := by rw [h.lg];rfl
    rw [scale,ht]
    apply Nat.mul_le_mul_right
    simpa [Vertex] using card_le_univ (s.low b)
  · intro live
    have r : Register.Represents a.index C.rows := decode_rep _ _
    exact ⟨fun x _ t => ⟨valid_emission h z.safe stage r z.model z.valid x t,
      fun _ u => unique h z.safe stage r z.model I x t u⟩,
      fun x _ _ le _ t => stable h z.safe stage r z.model I x le t,
      fun S k hk j hj => exact_uniform h z.safe stage r z.model z.valid live S k hk j hj,
      fast_uniform h z.safe stage r z.model z.valid live⟩

theorem build_time (h : Limits n L R) (o : Order n) (a : Live (Vertex n))
    (tag : Tags L a) (I : Input n) (le : b ≤ L) :
    resetCost L a I.degree o b ≤ 2*n*(12*L+19)+2 := by
  have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  rw [reset_cost,resetSlots_eq h tag I o le]
  exact (rebuild_spec a I.degree o b d h.nLarge).2

end Spanning.Memory.Single
