import LightEFTSpanners.CorrectedPaidRescaling

/-! Uniform signed register capacity. All matrix, normalization,
perceptron and row update operands fit a common base; the larger
scratch bound includes products and every partial dot product. -/
namespace LightEFTSpanners.StrictLP.Meter
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def baseBits (d r C : ℕ) := 2 + d + r + C + C*r + 8*d*d + (8*d*d*r)^2
def registers (d r C : ℕ) := baseBits d r C * 6 + 1

structure Operands (a : J → I → ℤ) (U : ℕ) : Prop where
  dim : Fintype.card I ≤ U
  grid : gridSize I ≤ U
  steps : rounds J (gridSize I) ≤ U
  matrix : ∀ j, Small (a j) U
  unit : unitSize a ≤ U
  scale : ∀ j, factor a j ≤ U
  norm : ∀ j, Small (scaled a j) U
  sum : ∀ t : List J, t.length ≤ rounds J (gridSize I) → Small (position (scaled a) t) U

theorem operands {a : J → I → ℤ} {C d r : ℕ} (ha : Sized a C)
    (hd : Fintype.card I ≤ d) (hr : Fintype.card J ≤ r) :
    Operands a (2^baseBits d r C) := by
  have hm : gridSize I ≤ 8*d*d := by unfold gridSize; gcongr
  have hn : rounds J (gridSize I) ≤ (8*d*d*r)^2 := by unfold rounds; gcongr
  have hb : C*Fintype.card J ≤ C*r := Nat.mul_le_mul_left C hr
  have hp : C*Fintype.card J ≤ baseBits d r C := by unfold baseBits; omega
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hq : baseBits d r C ≤ 2^baseBits d r C := Nat.lt_two_pow_self.le
  refine ⟨by apply le_trans _ hq; unfold baseBits; omega,
    by apply le_trans _ hq; unfold baseBits; omega,by apply le_trans _ hq; unfold baseBits; omega,
    fun j i => (ha j i).trans (Nat.pow_le_pow_right (by decide) (by unfold baseBits; omega)),
    (unit_upper ha).trans hi,fun j => (factor_upper ha j).trans hi,
    fun j i => (scaled_upper ha j i).trans hi,?_⟩
  intro t ht i
  apply (position_upper (scaled_upper ha) t i).trans
  apply (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=t.length)).le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold baseBits; omega)

/-- The two partial sums and last coordinate factor can be independent.
For an update use (b,b) for the first dot product and (x,b) for the second. -/
theorem scratch_mixed {d r C : ℕ} {x y z v : I → ℤ} {w u a : ℕ}
    (hd : Fintype.card I ≤ 2^baseBits d r C)
    (hx : Small x (2^baseBits d r C)) (hy : Small y (2^baseBits d r C))
    (hz : Small z (2^baseBits d r C)) (hv : Small v (2^baseBits d r C))
    (ha : a ≤ 2^baseBits d r C) (hw : w ≤ 2^baseBits d r C)
    (hu : u ≤ 2^baseBits d r C) (s t : Finset I) :
    (w^2 + (∑ i ∈ s, x i*y i).natAbs)*u + (∑ i ∈ t, z i*v i).natAbs*a <
      2^registers d r C := by
  let b := baseBits d r C
  let U := 2^b
  have hp : 4 ≤ U := by
    change 2^2 ≤ 2^baseBits d r C
    exact Nat.pow_le_pow_right (by decide) (by unfold baseBits; omega)
  have h3 {x y : I → ℤ} (hx : Small x U) (hy : Small y U) (p : Finset I) :
      (∑ i ∈ p, x i*y i).natAbs ≤ U^3 := by
    apply (partial_bound hx hy p).trans
    exact (Nat.mul_le_mul_right U (Nat.mul_le_mul_right U hd)).trans (by unfold U b; ring_nf; exact le_rfl)
  have h2 : w^2 ≤ U^3 := (Nat.pow_le_pow_left hw 2).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add h2 (h3 hx hy s)) hu)
    (Nat.mul_le_mul (h3 hz hv t) ha))
  rw [registers,pow_succ 2 (baseBits d r C * 6),pow_mul 2]
  change (U^3 + U^3)*U + U^3*U < U^6*2
  have h6 : 4*U^4 ≤ U^6 := by
    rw [show 6 = 2+4 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have : 0 < U^4 := by positivity
  linarith

theorem scratch_alter {d r C M : ℕ} {x b : I → ℤ}
    (hd : Fintype.card I ≤ 2^baseBits d r C)
    (hx : Small x (2^baseBits d r C)) (hb : Small b (2^baseBits d r C))
    (hM : M ≤ 2^baseBits d r C) (i : I) :
    (alter M b x i).natAbs < 2^registers d r C := by
  rw [alter,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (Int.natAbs_sub_le _ _).trans_lt
  rw [Int.natAbs_mul,Int.natAbs_mul]
  have h := Int.natAbs_add_le ((M:ℤ)^2) (b ⬝ᵥ b)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _).trans_lt
    (scratch_mixed hd hb hb hx hb (hb i) hM (hx i) univ univ)

theorem scratch {d r C : ℕ} {x y : I → ℤ} {w u : ℕ}
    (hd : Fintype.card I ≤ 2^baseBits d r C)
    (hx : Small x (2^baseBits d r C)) (hy : Small y (2^baseBits d r C))
    (hw : w ≤ 2^baseBits d r C)
    (hu : u ≤ 2^baseBits d r C) (s t : Finset I) :
    (w^2 + (∑ i ∈ s, x i*y i).natAbs)*u + (∑ i ∈ t, x i*y i).natAbs*w <
      2^registers d r C :=
  scratch_mixed hd hx hy hx hy hw hw hu s t

omit [Fintype I] in
theorem system_size [DecidableEq I] {rs : List (I → ℤ)} {A D B : ℕ}
    (h : Narrow rs A) (t : I) (hb : radius A D ≤ 2^B) : Sized (system t D rs) B := by
  intro j
  have hm : system t D rs j ∈ rows t D rs := List.get_mem _ _
  apply (small_iff _ _).mpr
  intro i
  have ho : |(Pi.single t 1 : I → ℤ) i| ≤ 1 := by
    by_cases he : i = t <;> simp [he]
  unfold radius at hb
  rcases List.mem_cons.mp hm with hh | hh
  · rw [hh]; omega
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hh
    rw [← he,relax,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,Nat.abs_cast]
    apply (add_le_add (mul_le_mul_of_nonneg_left (h r hr i) (Int.natCast_nonneg D)) ho).trans
    exact_mod_cast (show D*A+1 ≤ 2^B by omega)

end LightEFTSpanners.StrictLP.Meter
