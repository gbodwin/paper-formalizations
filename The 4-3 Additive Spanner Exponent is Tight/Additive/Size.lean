import Additive.Finite
import Additive.Box
namespace AdditiveLB.Box
open Fintype

/-- Parameters k=t^a, m=t^b. -/
def pn (d a b : ℕ) := d*b + d*(a+b) + 2*b
def vn (d a b : ℕ) := d*(a+b) + a + 2*b
def total (d a b : ℕ) := pn d a b + vn d a b + 2*a + 1
def power (d a b : ℕ) := pn d a b * 2
def coeff (d : ℕ) := 16*2^d*(d+2)
abbrev Space (d a b t : ℕ) := Node (Point d (t^a) (t^b)) (Pair d (t^a) (t^b)) (t^a)

theorem pairs (d a b t : ℕ) : card (Pair d (t^a) (t^b)) = t^pn d a b := by
  simp only [Pair,Dir,card_prod,card_fun,card_fin,pn,pow_add,pow_mul]
  ring

theorem vertices (d a b t : ℕ) :
    card (Point d (t^a) (t^b)) = 2^d*(d+2)*t^vn d a b := by
  simp only [Point,card_prod,card_fun,card_fin,vn,pow_add,pow_mul]
  ring

theorem tags (d a b t : ℕ) : card (Pair d (t^a) (t^b)) ^ 2 = t^power d a b := by
  rw [pairs,power,pow_mul]

theorem space_card (d a b t : ℕ) : card (Space d a b t) =
    2*(t^pn d a b * (t^a * (2^d*(d+2)*t^vn d a b))) * (6*t^a + 1 + 1) := by
  unfold Space Node Arc
  rw [card_prod,card_prod,card_prod,pairs,card_prod,card_bool,card_fin,card_fin,vertices,Base.radius]

theorem space_bounds (d a b t : ℕ) (ha : 0 < a) (ht : coeff d ≤ t) :
    t ≤ card (Space d a b t) ∧ card (Space d a b t) ≤ t^total d a b := by
  have hc : 0 < coeff d := by unfold coeff; positivity
  have h := hc.trans_le ht
  rw [space_card]
  have hpow := Nat.le_self_pow ha.ne' t
  constructor
  · apply hpow.trans
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^d*(d+2)*t^vn d a b))
      (le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < t^pn d a b))
        (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
          (Nat.le_mul_of_pos_right _ (by positivity))))
  · calc
      _ ≤ 2*(t^pn d a b * (t^a * (2^d*(d+2)*t^vn d a b))) * (8*t^a) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = t^(pn d a b + vn d a b + 2*a) * coeff d := by
        rw [coeff,pow_add,pow_add, mul_comm 2 a, pow_mul]
        ring
      _ ≤ _ := by unfold total; rw [pow_succ]; exact Nat.mul_le_mul_left _ ht

end AdditiveLB.Box
