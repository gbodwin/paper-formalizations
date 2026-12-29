import Unlayered.Relabel
import Unlayered.PairwiseGap

namespace Unlayered
open SimpleGraph Finset
namespace Pairwise.Param
noncomputable section
variable (P : Param) {n : ℕ} (hn : 4*P.A ≤ n)

def factor := max (2*(P.w*P.h)) ((P.A*P.directions.card)^2)

theorem demand_bounds (he : 2 ∣ n) :
    n ≤ (P.config hn).demands.card ∧
    (P.config hn).demands.card ≤ (P.A * P.directions.card)*n := by
  rw [(P.config hn).count]
  change n ≤ P.A/2*(n/2)*P.directions.card ∧
    P.A/2*(n/2)*P.directions.card ≤ (P.A * P.directions.card)*n
  constructor
  · have ha : 4 ≤ P.A :=
      (show 4 ≤ 16*P.c by have := P.cp; omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos P.jp))
    have hc : 0 < P.directions.card := by rw [P.direction_count]; exact Nat.mul_pos P.bp P.cp
    exact (Nat.mul_div_cancel' he).symm.le.trans
      ((Nat.mul_le_mul_right _ (by omega : 2 ≤ P.A/2)).trans (Nat.le_mul_of_pos_right _ hc))
  · rw [mul_right_comm P.A P.directions.card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.div_le_self ..) (Nat.div_le_self ..))

theorem root_bounds (he : 2 ∣ n) :
    Fintype.card (P.config hn).Node ≤ P.factor*(P.config hn).demands.card^2 ∧
    (P.config hn).demands.card^2 ≤ P.factor*Fintype.card (P.config hn).Node := by
  obtain ⟨hl,hu⟩ := P.node_bounds hn
  obtain ⟨hl',hu'⟩ := P.demand_bounds hn he
  constructor
  · refine hu.trans ?_
    rw [mul_comm (n*n),← mul_assoc,← sq]
    exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left hl' 2)
  · refine (Nat.pow_le_pow_left hu' 2).trans ?_
    rw [mul_pow,sq n]
    exact Nat.mul_le_mul (le_max_right ..) hl

theorem witness {b : ℕ} (hb : 256*b < P.c) (ht : b ≤ P.t) (N : ℕ) :
    ∃ k ≥ N, ∃ (G : Graph k) (Q : Finset (Fin k × Fin k)),
      k ≤ P.factor*Q.card^2 ∧ Q.card^2 ≤ P.factor*k ∧ Hard G Q b b := by
  let n := 2*(4*P.A + 4*P.t*P.A + N + 1)
  have hn : 4*P.A ≤ n := by unfold n; omega
  have he : 2 ∣ n := dvd_mul_right .. 
  have hnt : 4*P.t*P.A ≤ n := by unfold n; omega
  let C := P.config hn
  obtain ⟨G,Q,hQ,hg⟩ := hard_relabel C.product C.demands b b (by
    intro H hH hs
    obtain ⟨p,hp,hr,hg⟩ := P.gap hn hb he hnt H hH hs
    exact ⟨p,hp,hr,(add_le_add_right (ENat.natCast_le_natCast.mpr ht) _).trans hg⟩)
  have hn' : N ≤ Fintype.card C.Node := (show N ≤ n by unfold n; omega).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < n by unfold n; omega)).trans (P.node_bounds hn).1)
  obtain ⟨hl,hu⟩ := P.root_bounds hn he
  exact ⟨_,hn',G,Q,by rw [hQ]; exact hl,by rw [hQ]; exact hu,hg⟩

end
end Pairwise.Param

/-- The quantitative fixed-error theorem with an explicit outer parabola. -/
theorem theorem6 : Theorem6 := by
  refine ⟨1,?_⟩
  intro b _
  let c := 256*(b+1)
  let t := (c^102).factorial*(b+1)
  have ht : b+1 ≤ t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  let P : Pairwise.Param :=
    ⟨c,by unfold c; omega,by unfold c; omega,t,by omega,dvd_mul_right ..⟩
  exact ⟨P.factor,P.witness (show 256*b < c by unfold c; omega) (Nat.le_of_succ_le ht)⟩

/-- Arbitrary fixed error and a super-square-root number of prescribed pairs. -/
theorem theorem4 : Theorem4 := four_of_six theorem6
end Unlayered
