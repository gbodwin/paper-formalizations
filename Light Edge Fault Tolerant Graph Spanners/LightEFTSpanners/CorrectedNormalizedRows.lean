import LightEFTSpanners.CorrectedPerceptron

/-! Normalize all rows to a common height, retaining exact integer
arithmetic. Round one direction to a small integer grid. -/
namespace LightEFTSpanners.StrictLP
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def height (x : I → ℤ) : ℕ := max 1 (univ.sup fun i => (x i).natAbs)
def unitSize (a : J → I → ℤ) := ∏ j, height (a j)
def factor (a : J → I → ℤ) (j : J) := unitSize a / height (a j)
def scaled (a : J → I → ℤ) (j : J) : I → ℤ := (factor a j : ℤ) • a j

theorem height_pos (x : I → ℤ) : 0 < height x := lt_max_of_lt_left (by decide)
theorem unit_pos (a : J → I → ℤ) : 0 < unitSize a :=
  prod_pos fun _ _ => height_pos _

theorem factor_eq (a : J → I → ℤ) (j : J) :
    factor a j * height (a j) = unitSize a :=
  Nat.div_mul_cancel (dvd_prod_of_mem (fun i => height (a i)) (mem_univ j))

theorem factor_pos (a : J → I → ℤ) (j : J) : 0 < factor a j := by
  have h := unit_pos a
  rw [← factor_eq a j] at h
  exact Nat.pos_of_mul_pos_right h

theorem height_bound (x : I → ℤ) (i : I) : (x i).natAbs ≤ height x :=
  le_max_of_le_right (le_sup (f:=fun j => (x j).natAbs) (mem_univ i))

theorem scaled_bound (a : J → I → ℤ) (j : J) (i : I) : |scaled a j i| ≤ (unitSize a:ℤ) := by
  have h := Nat.mul_le_mul_left (factor a j) (height_bound (a j) i)
  rw [factor_eq] at h
  simpa only [scaled,Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast,Nat.cast_mul,
    Int.natCast_natAbs] using (Int.ofNat_le.mpr h)

theorem scaled_sq (a : J → I → ℤ) (j : J) :
    sq (liftQ (scaled a j)) ≤ Fintype.card I * (unitSize a:ℚ)^2 := by
  apply sq_le
  intro i
  unfold liftQ
  exact_mod_cast scaled_bound a j i

theorem scaled_iff (a : J → I → ℤ) (z : I → ℚ) : Strict (scaled a) z ↔ Strict a z := by
  unfold Strict
  apply forall_congr'
  intro j
  rw [scaled,lift_mul,smul_dotProduct,smul_eq_mul,Int.cast_natCast,
    mul_pos_iff_of_pos_left (by exact_mod_cast factor_pos a j)]

theorem scaled_peak {a : J → I → ℤ} {z : I → ℚ} (hz : Strict a z) (j : J) :
    ∃ i, |scaled a j i| = (unitSize a:ℤ) := by
  have hp : ∃ i, a j i ≠ 0 := by
    by_contra! hn
    have hh := hz j
    rw [show a j = 0 from funext hn,lift_zero,zero_dotProduct] at hh
    exact lt_irrefl _ hh
  obtain ⟨l,hl⟩ := hp
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨l,mem_univ _⟩ fun k => (a j k).natAbs
  have hs := le_sup (f:=fun k => (a j k).natAbs) (mem_univ l)
  have he : height (a j) = (a j i).natAbs := by unfold height; omega
  have h := factor_eq a j
  rw [he] at h
  refine ⟨i,?_⟩
  simpa only [scaled,Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast,Nat.cast_mul,
    Int.natCast_natAbs] using congrArg (Nat.cast : ℕ → ℤ) h

def grid (M U : ℕ) (x : I → ℤ) : I → ℤ := fun i => (M:ℤ) * x i / U

variable {M U : ℕ} {x : I → ℤ}

omit [Fintype I] in
theorem grid_error (h : 0 < U) (M : ℕ) (x : I → ℤ) (i : I) :
    0 ≤ (M:ℤ)*x i - U*grid M U x i ∧ (M:ℤ)*x i - U*grid M U x i < U := by
  have hu : (0:ℤ) < U := by exact_mod_cast h
  unfold grid
  rw [← Int.emod_def]
  exact ⟨Int.emod_nonneg _ hu.ne',Int.emod_lt_of_pos _ hu⟩

omit [Fintype I] in
theorem grid_bound (h : 0 < U) (M : ℕ) {i : I} (hx : |x i| ≤ (U:ℤ)) :
    |grid M U x i| ≤ (M:ℤ) := by
  have hu : (0:ℤ) < U := by exact_mod_cast h
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (Int.natCast_nonneg M)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (Int.natCast_nonneg M)
  obtain ⟨hc,hd⟩ := grid_error h M x i
  apply abs_le.mpr
  constructor
  · by_contra! hn
    have he := mul_le_mul_of_nonneg_left (show grid M U x i + 1 ≤ -(M:ℤ) by omega) hu.le
    linarith
  · apply le_of_mul_le_mul_left _ hu; linarith

omit [Fintype I] in
theorem grid_peak (h : 0 < U) (M : ℕ) {i : I} (hx : |x i| = (U:ℤ)) :
    |grid M U x i| = (M:ℤ) := by
  have hu : (U:ℤ) ≠ 0 := by omega
  unfold grid
  rcases (abs_eq (by omega : (0:ℤ) ≤ U)).mp hx with he|he
  · rw [he,Int.mul_ediv_cancel _ hu,Nat.abs_cast]
  · rw [he,mul_neg,← neg_mul,Int.mul_ediv_cancel _ hu,abs_neg,Nat.abs_cast]


theorem grid_thin (h : 0 < U) {z : I → ℚ}
    (ht : (M * (liftQ x ⬝ᵥ z))^2 ≤ Fintype.card I * (U:ℚ)^2 * sq z) :
    (liftQ (grid M U x) ⬝ᵥ z)^2 ≤ 4 * Fintype.card I * sq z := by
  let e := (M:ℚ) • liftQ x - (U:ℚ) • liftQ (grid M U x)
  have he : sq e ≤ Fintype.card I * (U:ℚ)^2 := by
    apply sq_le
    intro i
    change |(M:ℚ) * (x i:ℚ) - (U:ℚ) * (grid M U x i:ℚ)| ≤ _
    obtain ⟨ha,hb⟩ := grid_error h M x i
    have hh : |(M:ℤ)*x i - U*grid M U x i| ≤ (U:ℤ) := by rw [abs_of_nonneg ha]; exact hb.le
    exact_mod_cast hh
  have hh := (cauchy e z).trans (mul_le_mul_of_nonneg_right he (sq_ge _))
  unfold e at hh
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (U:ℚ)^2 by positivity)
  linear_combination 2 * ht + 2 * hh +
    sq_nonneg (2 * ((M:ℚ) * (liftQ x ⬝ᵥ z)) - (U:ℚ) * (liftQ (grid M U x) ⬝ᵥ z))

variable [LinearOrder J] [Nonempty J]

def solveStep (a : J → I → ℤ) (M : ℕ) : Option (I → ℤ) :=
  let w := scaled a
  let t := trail w (rounds J M)
  if (bad w t).Nonempty then some (grid M (unitSize a) (w (common t))) else none

theorem step_yes {a : J → I → ℤ} (h : solveStep a M = none) :
    ∃ z, Strict a z := by
  unfold solveStep at h
  dsimp only at h
  split at h
  · contradiction
  · exact ⟨_,(scaled_iff _ _).mp (done_strict ‹_›)⟩

theorem step_bound {a : J → I → ℤ} {b : I → ℤ} (h : solveStep a M = some b)
    (i : I) : |b i| ≤ (M:ℤ) := by
  unfold solveStep at h
  dsimp only at h
  split at h
  · cases h
    exact grid_bound (unit_pos _) _ (scaled_bound _ _ _)
  · contradiction

theorem step_no {a : J → I → ℤ} {b : I → ℤ} (hm : 0 < M)
    (h : solveStep a M = some b) {z : I → ℚ} (hz : Strict a z) :
    (M:ℚ)^2 ≤ sq (liftQ b) ∧ (liftQ b ⬝ᵥ z)^2 ≤ 4 * Fintype.card I * sq z := by
  unfold solveStep at h
  dsimp only at h
  split at h
  · rename_i hn
    cases h
    obtain ⟨i,hi⟩ := scaled_peak hz (common (trail (scaled a) (rounds J M)))
    constructor
    · apply le_trans _ (part_sq _ i)
      apply sq_le_sq.mpr
      rw [Nat.abs_cast,liftQ]
      exact_mod_cast (grid_peak (unit_pos a) M hi).ge
    · exact grid_thin (unit_pos a) (thin hm (scaled_sq a) (by positivity) hn
        ((scaled_iff a z).mpr hz))
  · contradiction

end LightEFTSpanners.StrictLP
