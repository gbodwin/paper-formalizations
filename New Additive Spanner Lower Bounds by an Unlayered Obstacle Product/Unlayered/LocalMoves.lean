import Unlayered.Potential
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid Inner Finset
noncomputable section
variable {P : Param} (R : Setup P)

abbrev insideGrid (P : Param) := graph P.w P.h P.r (InnerGrid.W P.c)

theorem crossing_length {s : Place P} (hs : Start P.r s) (b : P.Idx)
    (p : (insideGrid P).Walk s (target P.hi b)) :
    (P.L : ℝ)-2 ≤ (p.length : ℝ) := by
  have hr : 2*(P.c : ℤ) ≤ P.r := by linarith [radius_inner (P := P),sq_nonneg (P.c : ℤ)]
  have hg : Uses (insideGrid P) x y P.r P.c := by
    rw [Param.r,Nat.cast_pow];exact InnerGrid.generated_inner
  have h := crossing hr hg p P.w (by have := hs.1;omega) (spec P.hi b).choose_spec.2.2.2.1
  have hn : (P.L : ℤ)*P.r ≤ P.w := by unfold Param.w;push_cast;omega
  have ht : (P.L : ℤ) - 2 ≤ p.length := Int.le_of_mul_le_mul_right
    (by linarith only [h,hn]) (by exact_mod_cast P.rp : 0 < (P.r : ℤ))
  exact_mod_cast ht

theorem cap (a b : P.Idx) :
    R.advance a b ≤ B a ∧ (R.advance a b = B a → b = a) := by
  have hm : R.vecO b ∈ R.directions := mem_image_of_mem _ (mem_univ (address b))
  have hp : 0 < B a := by unfold B;have := P.mp;positivity
  obtain ⟨_,hu,he⟩ := (R.outerF a).strict hm
  refine ⟨mul_le_of_le_one_right hp.le hu,?_⟩
  intro h
  have hh := he (mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm))
  exact address_inj (R.family.injective hh)

/-- Lemma 11, using only the negative projected move distance. -/
theorem lemma11 (a b : P.Idx) (k : ℕ) :
    (P.L : ℝ) ≤ k + 4*(P.m : ℝ) - (-R.advance a b) := by
  linarith only [R.advance_lower a b,(R.size_B a).1,Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) P.m]

/-- Lemma 12. The projected distance of the zigzag is a difference. -/
theorem lemma12 (a b c : P.Idx) (k : ℕ) :
    4*(P.m : ℝ) ≤ 4*(P.m : ℝ) + (k + 4*(P.m : ℝ)) - (R.advance a c - R.advance a b) := by
  linarith only [R.advance_lower a b,(R.cap a c).1,Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) P.m]

/-- Lemma 13, allowing any input and any inner walk. -/
theorem lemma13 {a b : P.Idx} (h : a.2 ≠ b.2) {s : Place P} (hs : Start P.r s)
    (p : (insideGrid P).Walk s (target P.hi b)) :
    (R.d : ℝ) ≤ p.length + 4*(P.m : ℝ) - R.advance a b := by
  have hh := R.advance_upper h
  unfold B at hh
  linarith only [hh,(R.amount a).2,crossing_length hs b p,
    show (16 : ℝ) ≤ R.d by exact_mod_cast R.slack]

theorem inner_uses : Uses (insideGrid P) x y P.r P.c := by
  rw [Param.r,Nat.cast_pow];exact InnerGrid.generated_inner

theorem lemma14 (a : P.Idx) {s t : Place P} (ht : Start P.r t)
    (p : (insideGrid P).Walk s t) :
    potential a t - potential a s ≤ (p.length : ℝ) :=
  stationary radius_inner (P.valid a) inner_uses p (by unfold x;omega) ht.1

theorem same_cost {a b : P.Idx} (h : a.2 = b.2) {s : Place P}
    (p : (insideGrid P).Walk s (target P.hi b)) :
    potential a b.1.val - potential a s ≤ (p.length : ℝ) - len P.hi a := by
  have hk : len P.hi a = len P.hi b := (InnerGrid.translate P.hi P.divides a b h).1
  obtain ⟨hx,hy⟩ := (spec P.hi b).choose_spec.1
  rw [← hk,← h,P.components] at hx hy
  exact forward radius_inner (P.valid a) inner_uses p (k := len P.hi a)
    (by unfold x;omega) b.1.property.1 (sub_eq_iff_eq_add'.mpr hx) (sub_eq_iff_eq_add'.mpr hy)

theorem lemma16 {a b : P.Idx} (h : a.2 = b.2) {s : Place P}
    (p : (insideGrid P).Walk s (target P.hi b)) :
    0 ≤ (p.length : ℝ) + 4*(P.m : ℝ) - R.advance a b - (potential a b.1.val - potential a s) := by
  have hu := (R.cap a b).1
  unfold B at hu
  linarith only [hu,same_cost h p]
end
end Unlayered.Round.Setup
