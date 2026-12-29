import Unlayered.RoundGap
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid
open scoped Classical
noncomputable section
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

theorem population :
    P.c^5*R.directions.card ≤ R.T^2 ∧ R.T^2 ≤ 2000000000000000*(P.c^5*R.directions.card) := by
  rw [R.count,← mul_assoc,← pow_succ]
  obtain ⟨_,_,_,hl,hu⟩ := R.scale
  have hl' : 1000000000000000*P.c^6*P.β ≤ R.T^2 := by exact_mod_cast hl
  have hu' : R.T^2 ≤ 2000000000000000*P.c^6*P.β := by exact_mod_cast hu
  rw [mul_assoc] at hl' hu'
  exact ⟨(Nat.le_mul_of_pos_left _ (by decide)).trans hl',hu'⟩

theorem pair_scale :
    P.c^5*(R.config hn).demands.card ≤ R.T^5*n ∧
    R.T^5*n ≤ 4000000000000000*(P.c^5*(R.config hn).demands.card) := by
  have he : R.T^5*n = 2*(R.ro/2*n)*R.T^2 := by
    rw [← mul_assoc,Nat.mul_div_cancel' R.re,ro]; ring
  rw [R.pairs hn,← R.count,he]
  constructor <;> linarith only [Nat.mul_le_mul_left (R.ro/2*n) R.population.1,
    Nat.mul_le_mul_left (R.ro/2*n) R.population.2,Nat.zero_le (R.ro/2*n*R.T^2)]

theorem outer_pairs : (Grid.pairs (R.conditions hn)).card = (R.config hn).demands.card := by
  rw [pair_count,R.pairs hn,R.count,show 2*n/2 = n by omega]

include hn in
theorem outer_edges :
    let E := (edges (graph n (2*n) R.ro R.directions)).card
    P.c^5*E ≤ 2*(R.T^2*n*n) ∧ R.T^2*n*n ≤ 8000000000000000*(P.c^5*E) := by
  dsimp only
  obtain ⟨hl,hu⟩ := bounds (R.conditions hn)
  rw [R.outer_pairs hn] at hl hu
  have h₁ := Nat.mul_le_mul_left (P.c^5) hl
  have h₂ := Nat.mul_le_mul_left (P.c^5) hu
  have h₃ := Nat.mul_le_mul_right n (R.pair_scale hn).1
  have h₄ := Nat.mul_le_mul_right n (R.pair_scale hn).2
  constructor <;> apply Nat.le_of_mul_le_mul_right _ R.rp <;>
    rw [show R.T^5 = R.T^2*R.ro by unfold ro; ring] at h₃ h₄ <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem area_lower : P.c^104*P.L^2 ≤ P.w*P.h := by
  rw [exact_area]
  refine (le_of_eq (by ring : P.c^104*P.L^2 = P.L*(P.c^104*P.L))).trans ?_
  exact Nat.mul_le_mul (by unfold Param.L; nlinarith [Nat.zero_le (P.c*P.m)]) (beta (P := P)).1

theorem area_scale :
    P.c^116*(P.w*P.h) ≤ R.T^4 ∧ R.T^4 ≤ 10^32*(P.c^116*(P.w*P.h)) := by
  constructor
  · refine (Nat.mul_le_mul_left _ P.area).trans ?_
    rw [R.L,d,T]
    linarith only [Nat.zero_le (P.c^260*R.s^4)]
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (area_lower (P := P))))
    rw [R.L,d,T]
    linarith only [Nat.zero_le (P.c^260*R.s^4)]

theorem final_size :
    P.c^116*Fintype.card (R.config hn).Node ≤ 2*(R.T^4*(n*(2*n))) ∧
    R.T^4*(n*(2*n)) ≤ 10^32*(P.c^116*Fintype.card (R.config hn).Node) := by
  obtain ⟨hl,hu⟩ := (R.properties hn).vertices
  change n*(2*n)*(P.w*P.h) ≤ _ at hl
  change _ ≤ 2*(n*(2*n)*(P.w*P.h)) at hu
  constructor
  · linarith only [Nat.mul_le_mul_right (n*(2*n)) R.area_scale.1,Nat.mul_le_mul_left (P.c^116) hu]
  · linarith only [Nat.mul_le_mul_right (n*(2*n)) R.area_scale.2,Nat.mul_le_mul_left (P.c^116) hl]

theorem z_scale :
    P.c^111*((R.config hn).m+1) ≤ R.T^2 ∧
    R.T^2 ≤ 10^16*(P.c^111*((R.config hn).m+1)) := by
  rw [R.connector_length hn,
    show P.c^111*(4*P.m) = 4*P.c^110*P.L by unfold Param.L; ring,R.L,d,T]
  constructor <;> linarith only [Nat.zero_le (P.c^130*R.s^2)]

end
end Unlayered.Round.Setup
