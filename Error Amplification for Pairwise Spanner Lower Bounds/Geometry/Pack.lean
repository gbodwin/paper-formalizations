import Geometry.Cert
import Geometry.Layouts
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry
noncomputable section
variable {q r k F J Y n s i j : ℕ} {L : ℝ}

lemma budget (pk : r ≤ k) (pf : 0 < F) (pr : 0 < r) (width : F*q*Y = (r*k)^2)
    (scale : r*J = F) :
    48*(F*q)*Y*(F*q^2) + (2*r*r*q^2*(r*k) + 2*r*q^2*(r*k)^2*(4*J))
      + (2*r*q^2*(r*k) + 2*r*r*q^2*(r*k)*(12*F)) ≤ 84*(q^2*(r*k)^2*F) := by
  let m := q^2*(r*k)^2*F
  have first : 48*(F*q)*Y*(F*q^2) = 48*m := by
    unfold m; rw [← width]; ring
  have second : 2*r*q^2*(r*k)^2*(4*J) = 8*m := by
    unfold m; rw [← scale]; ring
  have le : r*r*q^2*(r*k)*F ≤ m := by
    calc
      _ = q^2*(r*k)*F*(r*r) := by ring
      _ ≤ q^2*(r*k)*F*(r*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pk)
      _ = _ := by unfold m; ring
  have le' := (Nat.le_mul_of_pos_right _ pf).trans le
  have le'' : r*q^2*(r*k) ≤ r*r*q^2*(r*k) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pr))
  change _ ≤ 84*m
  rw [first,second]
  linarith

theorem pack {D : Type} [Fintype D] (g : Chart D q r k F J Y)
    (card : Fintype.card D = r) (pk : r ≤ k) (pr : 0 < r)
    (width : F*q*Y = (r*k)^2) (scale : r*J = F)
    (size : 84*(q^2*(r*k)^2*F) ≤ n) (term : 2*r*q^2*(r*k) ≤ s)
    (price : (n : ℝ)^i * (s : ℝ)^j ≤ (L*((r*q^2*(r*k)^2*F : ℕ) : ℝ))^11) :
    Supply n s i j L := by
  apply g.make.supply
  · rw [Chart.box,card]
    exact (budget pk g.fp pr width scale).trans size
  · rw [card]; exact term
  · rw [card]; exact price

theorem planar {t z : ℕ} (pt : 0 < t) (pz : 0 < z)
    (size : 84*(t^22*z^4) ≤ n) (term : 2*t^11*z ≤ s)
    (price : (n : ℝ)^10 * (s : ℝ)^4 ≤ (L*((t^24*z^4 : ℕ) : ℝ))^11) :
    Supply n s 10 4 L := by
  let g := plane (q := t^2) (F := t^8*z^2) (J := t^6*z^2) (r := t^2) (k := t^3*z)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  apply pack g (Fintype.card_fin _) _ (by positivity) (by ring) (by ring)
  · convert size using 1; ring
  · convert term using 1; ring
  · convert price using 1; push_cast; ring
  · exact (Nat.pow_le_pow_right pt (by decide : 2 ≤ 3)).trans (Nat.le_mul_of_pos_right _ pz)

theorem spatial {t z : ℕ} (pt : 0 < t) (pz : 0 < z)
    (size : 84*(t^48*z^3) ≤ n) (term : 2*t^27*z ≤ s)
    (price : (n : ℝ)^9 * (s : ℝ)^6 ≤ (L*((t^54*z^3 : ℕ) : ℝ))^11) :
    Supply n s 9 6 L := by
  let g := space (q := t^3) (F := t^12*z) (J := t^6*z) (r := t^6) (k := t^9*z)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  have card : Fintype.card (Fin (t^3) × Fin (t^3)) = t^6 := by
    rw [Fintype.card_prod,Fintype.card_fin]; ring
  apply pack g card _ (by positivity) (by ring) (by ring)
  · convert size using 1; ring
  · convert term using 1; ring
  · convert price using 1; push_cast; ring
  · exact (Nat.pow_le_pow_right pt (by decide : 6 ≤ 9)).trans (Nat.le_mul_of_pos_right _ pz)
end
end Geometry
