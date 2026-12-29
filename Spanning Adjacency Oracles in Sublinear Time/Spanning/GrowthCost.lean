import Spanning.ScaleLevels

namespace Spanning.Levels
open Scales Limb
variable {n k j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r ρ : K}

theorem startup_bound (hn : 1 ≤ n) (k j : ℕ) :
    preparation n k j ≤ preparationFactor k j*n := by
  have a := Nat.le_mul_of_pos_right (1+(j+1)*(productCost (k+1)+8)) hn
  have b := Nat.le_mul_of_pos_right (12*(j+1)) hn
  unfold preparation preparationFactor
  rw [add_mul _ (12*(j+1)),add_mul _ 18]
  exact Nat.add_le_add (Nat.add_le_add a le_rfl) b

theorem time_scale (I : Input n) (hn : 2 ≤ n) (hp : 1 ≤ ρ) (k j : ℕ) :
    totalLimit I k j ρ + preparation n k j ≤
      (timeFactor n k j:K)*(n+I.graph.card/ρ) := by
  have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hp
  let m := (I.graph.card:K)/ρ
  have hm : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) pos.le
  have p : (preparation n k j:K) ≤ (preparationFactor k j:K)*(n+m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (Nat.cast_nonneg _))
    exact_mod_cast startup_bound (show 1 ≤ n by omega) k j
  rw [timeFactor,Nat.cast_add,add_mul]
  refine add_le_add ?_ p
  unfold totalLimit
  push_cast
  have t : (2:K)*n+4*j*m ≤ (2+4*j)*(n+m) := by
    rw [mul_add,add_mul,add_mul]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (show ((k:K)+1)*(2*n+4*j*m)*(priceFactor n j+(260+50*height n)) ≤ _
    from (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity))
      (show (0:K) ≤ priceFactor n j+(260+50*height n) by positivity)).trans_eq (by ring))
  unfold m
  exact le_of_eq (by ring)

theorem card_scale (n k j : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ ρ) :
    (n:K)*((k:K)+1+(48+24*j)*r*ρ^2) ≤ (edgeFactor k j:K)*(n*r*ρ^2) := by
  have z : 1 ≤ r*ρ^2 := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hp)
  unfold edgeFactor
  push_cast
  calc
    _ ≤ (n:K)*(((k:K)+1)*(r*ρ^2)+(48+24*j)*r*ρ^2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_right (by positivity) z) le_rfl) (Nat.cast_nonneg _)
    _ = _ := by ring

end Spanning.Levels
