import OnlineReachabilityPreservers.LateBuckets

/-! Keep the ordinary quadratic moment on the residual counts and
pay linearly for everything removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

theorem split {W L U H : ℕ} (bound : W ≤ 2*(U+H)) :
    min L W * W ≤ 4*U^2 + 4*L*H := by
  rcases le_total (2*U) L with left|right
  · calc
      _ ≤ min L W * (2*U+2*H) := Nat.mul_le_mul_left _ (by omega)
      _ = min L W * (2*U) + min L W * (2*H) := by ring
      _ ≤ (2*(U+H)) * (2*U) + L * (2*H) := by gcongr <;> omega
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right H left]
  · calc
      _ ≤ L*(2*(U+H)) := Nat.mul_le_mul (min_le_left _ _) bound
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right U right,Nat.zero_le (L*H)]

variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
local notation "Before" => SourceAudit.BeforeIn

def volume (g : ℕ → I → ℕ) (D : ℕ) (i : I) := ∑ j ∈ bands D, 2^j*g j i

theorem payment {paths : I → List V} (free : HalfBridgeFree (Before paths) 4)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {D L h : ℕ} (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D)
    (b : I) (length : (paths b).length ≤ L) (hh : h ≤ D) (hd : 0 < D)
    (g : ℕ → I → ℕ) {C : ℝ} (hc : 0 ≤ C)
    (cost : ∀ j, (∑ i, ((((paths i).toFinset ∩ listDegreeBucket paths b h j).card - g j i : ℕ) : ℝ))
      ≤ C*(listDegreeBucket paths b h j).card) :
    ((off paths b h).card:ℝ) ≤
      4*(∑ i, (volume g D i:ℝ)^2) + 8*C*(L:ℝ)^2*(D:ℝ)^2 := by
  let e (j) (i) := ((paths i).toFinset ∩ listDegreeBucket paths b h j).card - g j i
  have pay : (off paths b h).card ≤ 4*(∑ i, (volume g D i)^2) + (4*L)*∑ i, volume e D i := by
    refine (weighted free unique b h L length).trans ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply split
    refine (per_path unique degree b h i).trans (Nat.mul_le_mul_left _ ?_)
    unfold volume
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ (by unfold e; omega)
  have cap : (∑ i, (volume e D i:ℝ)) ≤ C*((L:ℝ)*D*(2*D)) := by
    simp only [volume,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ bands D, (2:ℝ)^j*(C*(listDegreeBucket paths b h j).card) := by
        apply sum_le_sum
        intro j _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cost j) (by positivity)
      _ = C * (↑(∑ j ∈ bands D, 2^j * (listDegreeBucket paths b h j).card) : ℝ) := by
        simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact_mod_cast (total unique degree b h L length).trans (Nat.mul_le_mul_left (L*D) (by omega : h+1 ≤ 2*D))
  calc
    _ ≤ 4*(∑ i, (volume g D i:ℝ)^2) + (4*(L:ℝ))*∑ i, (volume e D i:ℝ) := by exact_mod_cast pay
    _ ≤ 4*(∑ i, (volume g D i:ℝ)^2) + (4*(L:ℝ))*(C*(L*D*(2*D))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by positivity))
    _ = _ := by ring

end OnlineReachabilityPreservers.Late
