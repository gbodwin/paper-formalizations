import LightEFTSpanners.CorrectedConstructiveSeed

/-! Bound the sizes of the signed integers in the rescaling
procedure. Dot product bounds apply to every partial sum as well.
The cost model may choose any fixed summation order. -/
namespace LightEFTSpanners.StrictLP
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def Small (x : I → ℤ) (u : ℕ) := ∀ i, (x i).natAbs ≤ u
def Sized (a : J → I → ℤ) (B : ℕ) := ∀ j, Small (a j) (2^B)

omit [Fintype I] in
theorem small_iff (x : I → ℤ) (u : ℕ) : Small x u ↔ ∀ i, |x i| ≤ (u:ℤ) := by
  unfold Small
  exact forall_congr' fun i => by rw [← Int.natCast_natAbs,Int.ofNat_le]

variable {u v B : ℕ} {x y : I → ℤ} {a : J → I → ℤ}

theorem partial_bound (hx : Small x u) (hy : Small y v) (s : Finset I) :
    (∑ i ∈ s, x i*y i).natAbs ≤ Fintype.card I*u*v := by
  have hh : |∑ i ∈ s, x i*y i| ≤ ∑ _i ∈ s, (↑(u*v):ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul ((small_iff _ _).mp hx i) ((small_iff _ _).mp hy i) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul,← Int.natCast_natAbs,Int.ofNat_le] at hh
  rw [mul_assoc]
  exact hh.trans (Nat.mul_le_mul_right _ (card_le_univ _))

theorem dot_bound (hx : Small x u) (hy : Small y v) :
    (x ⬝ᵥ y).natAbs ≤ Fintype.card I*u*v := partial_bound hx hy univ

theorem height_upper (h : Small x (2^B)) : height x ≤ 2^B :=
  max_le (by exact Nat.one_le_two_pow) (Finset.sup_le fun i _ => h i)

theorem unit_upper (h : Sized a B) : unitSize a ≤ 2^(B * Fintype.card J) := by
  rw [pow_mul]
  simpa [unitSize] using (prod_le_prod (s:=univ) fun j _ => height_upper (h j))

theorem factor_upper (h : Sized a B) (j : J) : factor a j ≤ 2^(B * Fintype.card J) :=
  (Nat.div_le_self _ _).trans (unit_upper h)

theorem scaled_upper (h : Sized a B) (j : J) :
    Small (scaled a j) (2^(B * Fintype.card J)) := by
  apply (small_iff _ _).mpr
  exact fun i => (scaled_bound _ _ _).trans (Int.ofNat_le.mpr (unit_upper h))

omit [Fintype I] [Fintype J] in
theorem position_upper {w : J → I → ℤ} (h : ∀ j, Small (w j) u) (t : List J) :
    Small (position w t) (t.length * u) := by
  intro i
  induction t with
  | nil => simp [position]
  | cons j t ih =>
    rw [position_cons,Pi.add_apply,List.length_cons,Nat.succ_mul,add_comm _ u]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h j i) ih)

def multiplier (d M : ℕ) := (1+2*d)*M*M

theorem alter_size {M : ℕ} (hx : Small x u) (hy : Small y M) :
    Small (alter M y x) (multiplier (Fintype.card I) M * u) := by
  have ha : ((M:ℤ)^2 + y ⬝ᵥ y).natAbs ≤ M^2 + Fintype.card I*M*M := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.add_le_add_left (dot_bound hy hy) _
  intro i
  rw [alter,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul ha (hx i)) (Nat.mul_le_mul (dot_bound hx hy) (hy i))).trans
  unfold multiplier
  exact le_of_eq (by ring)

omit [Fintype J] in
theorem alter_bits {M : ℕ} (ha : Sized a B) (hy : ∀ i, |y i| ≤ (M:ℤ)) :
    Sized (fun j => alter M y (a j)) (B + multiplier (Fintype.card I) M) := by
  intro j i
  rw [pow_add,mul_comm]
  exact (alter_size (ha j) ((small_iff _ _).mpr hy) i).trans
    (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

end LightEFTSpanners.StrictLP
