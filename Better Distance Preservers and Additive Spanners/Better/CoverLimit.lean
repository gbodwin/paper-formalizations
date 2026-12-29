import Better.RimRate
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b D E B L : ℕ}

/-- Even if all hubs are free, the packing branch forces a global
volume constraint whenever no doubled ball qualifies as huge. -/
theorem Design.limit (A : Design G a b D E) (positive : 0 < Fintype.card V)
    (localCap : ∀ x, (ball G x (4*(b^3*D))).card ≤ B)
    (bigCap : ∀ x, (ball G x (10*(b^3*D))).card ≤ L)
    (small : 64*B < b^4*E^2) :
    ∃ k : ℕ, Fintype.card V ≤ (k+1)*L ∧ k^2 ≤ B*E^2 := by
  classical
  let M := b^3*D
  obtain ⟨S,sub,disj,hit⟩ := greedy G (fun _ => 4*M) A.C
  have mass : Fintype.card V ≤ S.card*L := by
    let U := fun x => ball G x (10*M)
    have all : univ ⊆ S.biUnion U := by
      intro x _
      obtain ⟨v,hv,hx⟩ := A.cover x
      obtain ⟨u,hu,near⟩ := hit v hv
      have rad : A.R v ≤ 2*M := (A.radius v hv).2
      exact mem_biUnion.mpr ⟨u,hu,in_ball.mpr (combine (in_ball.mp near)
        (in_ball.mp hx) (by omega))⟩
    rw [← card_univ]
    exact (card_le_card all).trans (card_biUnion_le.trans
      ((sum_le_sum (s := S) (fun x _ => bigCap x)).trans (by simp)))
  have ne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right (positive.trans_le mass))
  obtain ⟨c,hc,max⟩ := exists_max_image S A.key ne
  have bound : (ball G c (2*A.R c)).card ≤ B :=
    (card_le_card (ball_mono (by have := (A.radius c (sub hc)).2; omega))).trans (localCap c)
  have pack := ((A.test c (sub hc)).resolve_left (by omega)).2
  have dis : (↑(S.erase c) : Set V).PairwiseDisjoint (fun d => ball G d (2*A.R d)) := by
    intro x hx y hy different
    have sx := (mem_erase.mp hx).2
    have sy := (mem_erase.mp hy).2
    have f (v) (h : v ∈ S) : 2*A.R v ≤ 4*M := by
      have r : A.R v ≤ 2*M := (A.radius v (sub h)).2
      omega
    exact Disjoint.mono (ball_mono (f _ sx)) (ball_mono (f _ sy)) (disj sx sy different)
  refine ⟨(S.erase c).card,by rwa [card_erase_add_one hc],?_⟩
  exact (pack _ (Subset.trans (erase_subset _ _) sub) (notMem_erase _ _)
    (fun v h => max v (mem_erase.mp h).2) dis).trans (Nat.mul_le_mul_right _ bound)

end Better.Balls
