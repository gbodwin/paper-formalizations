import LoopSupport
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Loops
open Calibrated Algorithmic Algorithmic.Quad Algorithmic.Fast GraphRegularity.Dynamic Ratio
variable {V : Type} [Fintype V] [Nonempty V] {A : Mat V}
variable {C ε : ℝ} {κ s a : ℕ} {Q : Mat V → Cut V}

def useDP (A : Mat V) := 0 < m A ∧ loops A ≤ m A
def solve (A : Mat V) (Q : Mat V → Cut V) (κ : ℕ) (ε : ℝ) : Solver V :=
  if useDP A then run A (tol κ (ε/2) (m A)) Q κ else bestSide A (pool A)

omit [Nonempty V] in
theorem adjusted (bin : Binary A) (hc : 0 ≤ C)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) :
    ∃ d, Pseudo A d s (2*C*m A) := by
  obtain ⟨d,h⟩ := pr
  refine ⟨d,h.1,h.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (interval A bin.nn).2 hc]

theorem conclusions (bin : Binary A) (he : 0 < ε) (hu : ε ≤ 1)
    (hq : Oracle.Guarantee Q κ) :
    schemes A ε (ε*m A/4) (solve A Q κ ε) := by
  obtain ⟨T,ht,hg⟩ := half (off A) bin.offnn (fun i => by simp [off])
  rw [same] at hg
  unfold solve
  split
  · rename_i h
    have e : m A ≤ 2*m (off A) := by
      have l := h.2
      unfold m at *
      linarith only [l,total_split A]
    refine bundle he hu (by linarith only [mul_le_mul_of_nonneg_left e he.le] :
      ε*m A/4 ≤ ε*m (off A)/2) ?_ ht hg
    intro ok b S hs
    have result := calibrated (A := A) (show 0 < ε/2 by positivity) h.1 hq ok b S hs
    rw [show ε/2*m A/2 = ε*m A/4 by ring] at result
    exact result
  · have hm : 0 ≤ m A := div_nonneg (sum_nonneg fun _ _ => bin.nn _) (by norm_num)
    have lift (ok : ℕ → Prop) (b : Bool) (h : ok T.card) :
        additive A (ε*m A/4) (bestSide A (pool A)) ok b :=
      ⟨(exact_support bin ok b T h).1,fun S hs => (exact_support bin ok b S hs).2.trans
        (le_add_of_nonneg_right (by positivity))⟩
    have rel (ok : ℕ → Prop) : relative A ε (bestSide A (pool A)) ok := by
      intro S hs
      have nn : 0 ≤ Dynamic.score A S := sum_nonneg fun i _ => by
        split; exact bin.nn i; exact le_rfl
      exact (mul_le_of_le_one_left nn (by linarith : 1-ε ≤ 1)).trans
        (exact_support bin ok true S hs).2
    exact ⟨lift free true trivial,lift _ true ht,lift _ false ht,rel _,rel _⟩

theorem size_bound (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : Oracle.Guarantee Q κ) (bin : Binary A) (he : 0 < ε) (hu : ε ≤ 1)
    (hc : 0 ≤ C) (ha : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) :
    if useDP A then
      Cap (initial A (tol κ (ε/2) (m A)) Q κ) (Fast.factor κ a) ⌈4/ε⌉₊
    else (pool A).card ≤ 2^⌈128*(2*C)^2⌉₊ * (Fintype.card V+1) := by
  have p := adjusted bin hc pr
  have scale := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hs
  have left := (le_max_left _ _).trans scale
  have right := (le_max_right _ _).trans scale
  split
  · rename_i h
    have den : 2/(ε/2) ≤ (⌈4/ε⌉₊:ℝ) := by rw [show 2/(ε/2) = 4/ε by ring]; exact Nat.le_ceil _
    have need : Calibrated.budget a ⌈4/ε⌉₊ ≤ s := by
      have le : (⌈4/ε⌉₊:ℝ) ≤ 5/ε := by
        apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4/ε)).le.trans
        field_simp; linarith
      have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2)
        (sq_nonneg (a:ℝ))
      have g : (a:ℝ)^2 * (5/ε)^2 ≤ s := by field_simp; linarith only [left]
      unfold Calibrated.budget
      rw [mul_pow]
      exact_mod_cast j.trans g
    exact cap vec hk hq h.1 (by positivity) ha factorA den need p
  · rename_i h
    apply (size A).trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    suffices hw : 2*m A ≤ 128*(2*C)^2 by
      exact_mod_cast ((few bin).trans hw).trans (Nat.le_ceil _)
    by_cases hp : 0 < m A
    · have heavy : m A < loops A := lt_of_not_ge (fun g => h ⟨hp,g⟩)
      have small : (s:ℝ)*ε^2 ≤ s := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ he.le hu)
      have room : 8*(2*C) ≤ Real.sqrt s :=
        Real.le_sqrt_of_sq_le (by linarith only [right,small,sq_nonneg C])
      have pos : 0 < s := Nat.cast_pos.mp
        (lt_of_lt_of_le (by positivity : (0:ℝ) < 25*(a:ℝ)^2) (left.trans small))
      linarith only [loop_bound bin (by positivity) pos room heavy p,sq_nonneg C]
    · linarith only [le_of_not_gt hp,sq_nonneg C]

end GraphRegularity.Loops
