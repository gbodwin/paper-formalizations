import Unlayered.PrunedRoutes
namespace Unlayered.Round
open Unlayered.Pairwise Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Setup
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

theorem live_nodes :
    n*n ≤ Fintype.card (R.config hn).Live ∧
    Fintype.card (R.config hn).Live ≤ 4*(n*n*(P.w*P.h)) := by
  obtain ⟨hl,hu⟩ := (R.config hn).live_bounds
  refine ⟨?_,hu.trans (R.node_bounds hn).2⟩
  exact ((Nat.mul_le_mul_left n (show n ≤ 2*n by omega)).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos P.wp P.hp))).trans hl

theorem live_root :
    Fintype.card (R.config hn).Live ≤ R.factor*(R.config hn).liveDemands.card^2 ∧
    (R.config hn).liveDemands.card^2 ≤ R.factor*Fintype.card (R.config hn).Live := by
  rw [(R.config hn).live_pairs,← (R.config hn).count]
  have hu := (R.config hn).live_bounds.2.trans (R.root_bounds hn).1
  refine ⟨hu,(Nat.pow_le_pow_left (R.demand_bounds hn).2 2).trans ?_⟩
  rw [mul_pow,sq n]
  exact Nat.mul_le_mul (le_max_right ..) (R.live_nodes hn).1

include hn in
theorem live_graph {b : ℕ} (hb : 256*b < P.c) (ht : 4*R.d*R.ro ≤ n) :
    ∃ k ≥ n, ∃ (G : Graph k) (Q : Finset (Fin k × Fin k)),
      k ≤ 4*(n*n*(P.w*P.h)) ∧ k ≤ R.factor*Q.card^2 ∧
      Q.card^2 ≤ R.factor*k ∧ Hard G Q b R.d := by
  let C := R.config hn
  obtain ⟨G,Q,hQ,hg⟩ := hard_relabel C.pruned C.liveDemands b R.d (R.gap_pruned hn hb ht)
  obtain ⟨hl,hu⟩ := R.live_nodes hn
  obtain ⟨hl',hu'⟩ := R.live_root hn
  refine ⟨_,?_,G,Q,hu,by rw [hQ];exact hl',by rw [hQ];exact hu',hg⟩
  exact (Nat.le_mul_of_pos_right n ((Nat.mul_pos (by decide : 0 < 4) R.rp).trans_le hn)).trans hl

end Setup

namespace Pruned
/-- The witnesses here have every unused extension slot removed. -/
theorem theorem5 : Theorem5 := by
  refine ⟨10^14*16384^80,1,?_⟩
  intro b hb N
  obtain ⟨P,R,hc,hd⟩ := parameters b hb N
  have hn : 4*R.ro ≤ 4*R.d*R.ro :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ R.dp)
  obtain ⟨k,hk,G,Q,hs,_,_,hh⟩ := R.live_graph hn (show 256*b < P.c by omega) le_rfl
  have ht := (Nat.le_mul_of_pos_left R.d (by decide : 0 < 4)).trans
    (Nat.le_mul_of_pos_right _ R.rp)
  refine ⟨k,hd.trans (ht.trans hk),G,R.d,?_,?_⟩
  · have he := hs.trans R.seventh
    rw [hc,mul_pow 16384 b,← mul_assoc] at he
    exact he
  · intro H hH he
    obtain ⟨p,_,hr,hg⟩ := hh H hH he
    exact ⟨p,mem_univ _,hr,hg⟩

theorem theorem6 : Theorem6 := by
  refine ⟨1,?_⟩
  intro b hb
  obtain ⟨P,R,hc,hd⟩ := parameters b hb b
  refine ⟨R.factor,?_⟩
  intro N
  let n := 4*R.ro+4*R.d*R.ro+N
  have hn : 4*R.ro ≤ n := by unfold n;omega
  obtain ⟨k,hk,G,Q,_,hl,hu,hh⟩ := R.live_graph hn (show 256*b < P.c by omega)
    (by unfold n;omega)
  refine ⟨k,(by unfold n at hk;omega),G,Q,hl,hu,?_⟩
  intro H hH hs
  obtain ⟨p,hp,hr,hg⟩ := hh H hH hs
  exact ⟨p,hp,hr,(add_le_add_right (ENat.natCast_le_natCast.mpr hd) _).trans hg⟩

theorem theorem2 : Theorem2 := two_of_five theorem5
theorem theorem4 : Theorem4 := four_of_six theorem6

end Pruned
end
end Unlayered.Round
