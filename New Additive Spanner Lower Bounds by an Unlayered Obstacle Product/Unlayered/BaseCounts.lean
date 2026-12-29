import Unlayered.WalkEdges
import Unlayered.Angles
namespace Unlayered.Grid
open SimpleGraph Finset Annulus
open scoped Classical
noncomputable section
variable {w h r : ℕ} {W : Finset Vec}

/-- Lemma 2, with the angular hypotheses expressed in radians. -/
theorem angular_shape {ψ : ℝ} {v : Vec} (hw : 0 < w) (hx : 0 < v.1)
    (ha : 0 ≤ angle v) (hb : angle v ≤ ψ) (hc : ψ ≤ Real.pi/4)
    (ht : Real.tan ψ ≤ (h : ℝ)/(2*w)) :
    0 ≤ v.2 ∧ 2*(w : ℤ)*v.2 ≤ (h : ℤ)*v.1 := by
  have hp : 0 < (v.1 : ℝ) := by exact_mod_cast hx
  have hm : slope v ≤ Real.tan ψ := by
    rw [← Real.arctan_le_arctan_iff,Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact hb
  have hn : 0 ≤ slope v := Real.arctan_nonneg.mp ha
  have hu := hm.trans ht
  unfold Annulus.slope at hn hu
  rw [le_div_iff₀ hp,zero_mul] at hn
  rw [div_le_div_iff₀ hp (by positivity),mul_comm (v.2 : ℝ)] at hu
  exact ⟨by exact_mod_cast hn,by exact_mod_cast hu⟩

theorem floor_bound (n : ℕ) (hn : 2 ≤ n) : n ≤ 3*(n/2) ∧ 2*(n/2) ≤ n := by omega

variable (hg : Conditions w h r W)

theorem pair_bounds (hr : 2 ≤ r) (hh : 2 ≤ h) :
    r*h*W.card ≤ 9*(pairs hg).card ∧ 4*(pairs hg).card ≤ r*h*W.card := by
  rw [pair_count hg]
  obtain ⟨ha,hb⟩ := floor_bound _ hr
  obtain ⟨hc,hd⟩ := floor_bound _ hh
  constructor <;> linarith only [Nat.mul_le_mul_right W.card (Nat.mul_le_mul ha hc),
    Nat.mul_le_mul_right W.card (Nat.mul_le_mul hb hd)]

include hg in
theorem edge_bounds (hr : 2 ≤ r) (hh : 2 ≤ h) :
    w*h*W.card ≤ 18*(edges (graph w h r W)).card ∧
    2*(edges (graph w h r W)).card ≤ w*h*W.card := by
  obtain ⟨hl,hu⟩ := bounds hg
  obtain ⟨ha,hb⟩ := pair_bounds hg hr hh
  constructor <;> apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r) <;>
    linarith only [hl,hu,Nat.mul_le_mul_right w ha,Nat.mul_le_mul_right w hb]

end
end Unlayered.Grid
