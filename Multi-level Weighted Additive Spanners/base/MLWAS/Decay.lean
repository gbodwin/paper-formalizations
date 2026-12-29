import MLWAS.Subset
import MLWAS.Levels
namespace MLWAS
open Finset
noncomputable section
open scoped Classical

variable {V E : Type} {G : Graph V} {L : ℕ} {P : Problem E} {f : ℕ → Finset E}
  {S : ℕ → Finset V} {α b D : ℝ}

def Decay (L : ℕ) (S : ℕ → Finset V) (α : ℝ) :=
  ∀ i, i+1 < L → ((S (i+1)).card : ℝ) ≤ α * (S i).card

theorem series (r : ℝ) (L : ℕ) :
    (∑ i ∈ range L, ((i:ℝ)+1) * r^i) * (1-r)^2 + r^L * (1+L*(1-r)) = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,pow_succ,Nat.cast_succ]
    convert ih using 1
    ring

theorem decay_power (ha : 0 < α) (hb : 0 < b) (shrink : Decay L S α)
    (i : ℕ) (hi : i < L) :
    ((S i).card:ℝ)^b ≤ (α^b)^i * ((S 0).card:ℝ)^b := by
  induction i with
  | zero => simp
  | succ i ih =>
    apply (Real.rpow_le_rpow (by positivity) (shrink i hi) hb.le).trans
    rw [Real.mul_rpow ha.le (by positivity),pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)

/-- D can be any nonnegative C n^a, independent of i. -/
theorem theorem_six (ha : 0 < α) (hu : α < 1) (hb : 0 < b)
    (shrink : Decay L S α) (hd : 0 ≤ D) (ok : ∀ i < L, Valid P i (f i))
    (bound : ∀ i < L, ((f i).card:ℝ) ≤ D * ((S i).card:ℝ)^b) :
    Feasible P L (each L f) ∧
    (cost L (each L f):ℝ) ≤ D * ((S 0).card:ℝ)^b / (1-α^b)^2 := by
  have r := Real.rpow_lt_one ha.le hu hb
  have rr : 0 < 1-α^b := sub_pos.mpr r
  obtain ⟨h,k⟩ := each_spec ok
  refine ⟨h,(Nat.cast_le.mpr k).trans ?_⟩
  rw [Nat.cast_sum]
  calc
    _ ≤ (D*((S 0).card:ℝ)^b) * ∑ i ∈ range L, ((i:ℝ)+1) * (α^b)^i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have lt := mem_range.mp hi
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      apply (mul_le_mul_of_nonneg_left ((bound i lt).trans
        (mul_le_mul_of_nonneg_left (decay_power ha hb shrink i lt) hd)) (by positivity)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      have rem : 0 ≤ (α^b)^L * (1+L*(1-α^b)) := by positivity
      linarith [series (α^b) L]

def network (G : Graph V) (B : ℕ) (S : ℕ → Finset V) (nested : Antitone S) :
    Problem (Sym2 V) where
  edges := G.E
  test i H := ∀ x ∈ S i, ∀ y ∈ S i, Covers G H B x y
  full _ _ _ _ _ _ p := ⟨_,p,Nat.le_add_right ..⟩
  relax h sub q x hx y hy := (q x (nested h hx) y (nested h hy)).mono sub

theorem weighted_decay [Fintype V] (G : Graph V) (nested : Antitone S)
    (ha : 0 < α) (hu : α < 1) (shrink : Decay L S α) :
    Feasible (network G (2*G.W) S nested) L (each L (solve G ∘ S)) ∧
    (cost L (each L (solve G ∘ S)):ℝ) ≤
      24 * Fintype.card V * G.W * Real.sqrt (S 0).card / (1-Real.sqrt α)^2 := by
  simp only [Real.sqrt_eq_rpow]
  apply theorem_six ha hu (by norm_num) shrink (by positivity)
  · exact fun i _ => (subsetwise G (S i)).1
  · intro i _
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using (subsetwise G (S i)).2

theorem corollary_seven [Fintype V] (G : Graph V) (unit : G.W = 1) (nested : Antitone S)
    (ha : 0 < α) (hu : α < 1) (shrink : Decay L S α) :
    Feasible (network G 2 S nested) L (each L (solve G ∘ S)) ∧
    (cost L (each L (solve G ∘ S)):ℝ) ≤
      24 * Fintype.card V * Real.sqrt (S 0).card / (1-Real.sqrt α)^2 := by
  simpa [unit] using weighted_decay G nested ha hu shrink

end
end MLWAS
