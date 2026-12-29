import LightEFTSpanners.CorrectedPlanProof
import Mathlib.Data.Rat.Floor

/-! No LP, seed, forest, assignment, accuracy event, or comparison
witness is supplied to these reference implementations. They use
exponential preprocessing. The bounds in Guarantee count random bits,
the named list preparation metric, and controller work only. -/
namespace LightEFTSpanners.Raw
open LightSpanners CorrectedRuntime
variable {n : ℕ}

def extra (eta : ℚ) (f : ℕ) : ℕ := ⌊eta*(f:ℚ)⌋₊

def algorithmTwo (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps : ℚ) :=
  (reference n).plan xs hv (2*f) f 1 k s eps

def algorithmThree (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps eta : ℚ) :=
  (reference n).plan xs hv (2*f+extra eta f) f (extra eta f+1) k s eps

theorem extra_eq (eta : ℚ) (f : ℕ) : extra eta f = ⌊(eta:ℝ)*(f:ℝ)⌋₊ := by
  rw [extra,← Int.floor_toNat,← Int.floor_toNat,
    ← Rat.floor_cast (α:=ℝ) (eta*(f:ℚ)),Rat.cast_mul,Rat.cast_natCast]

theorem budget_eq {eta : ℚ} (heta : 0 < eta) (f : ℕ) :
    2*f+extra eta f = ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ := by
  rw [extra_eq,rounded_fault_budget f (by exact_mod_cast heta.le : 0 ≤ (eta:ℝ))]

theorem producers_two (p : Producers n) (hp : p.Correct)
    (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) :
    Guarantee xs (2*f) f k s eps (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
      (p.plan xs hv (2*f) f 1 k s eps) := by
  apply p.guarantee hp xs hv _ f 1 k s eps _ le_rfl hf (by decide) hk heps
  simp

theorem producers_three (p : Producers n) (hp : p.Correct)
    (xs : List (Row n)) (hv : Valid xs) (f k s : ℕ) (eps eta : ℚ)
    (hf : 2≤f) (hk : 0<k) (heps : 0<eps) (heta : 0<eta) :
    Guarantee xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
      (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
      (p.plan xs hv (2*f+extra eta f) f (extra eta f+1) k s eps) := by
  rw [← budget_eq heta]
  apply p.guarantee hp xs hv _ f _ k s eps _ (by omega) hf (Nat.succ_pos _) hk heps
  rw [extra_eq]
  let L := extremalLightness n ((1+(eps:ℝ))*(2*k))
  have hL : 0 ≤ L := extremalLightness_nonneg n (threshold heps hk).2
  have hr : 0 < (eta:ℝ) := by exact_mod_cast heta
  have h := rounded_charging_le f hr (mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) hL)
  have hm : 1+256*(f:ℝ)*L/(⌊(eta:ℝ)*(f:ℝ)⌋₊+1:ℕ) ≤ 1+256*L/(eta:ℝ) := by
    convert h using 1 <;> ring
  exact add_le_add_right (le_of_add_le_add_left hm) 2

theorem algorithmTwo_guarantee (xs : List (Row n)) (hv : Valid xs)
    (f k s : ℕ) (eps : ℚ) (hf : 2≤f) (hk : 0<k) (heps : 0<eps) :
    Guarantee xs (2*f) f k s eps (2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k)))
      (algorithmTwo xs hv f k s eps) :=
  producers_two _ (reference_correct n) xs hv f k s eps hf hk heps

theorem algorithmThree_guarantee (xs : List (Row n)) (hv : Valid xs)
    (f k s : ℕ) (eps eta : ℚ) (hf : 2≤f) (hk : 0<k) (heps : 0<eps) (heta : 0<eta) :
    Guarantee xs ⌊(2+(eta:ℝ))*(f:ℝ)⌋₊ f k s eps
      (2+256*extremalLightness n ((1+(eps:ℝ))*(2*k))/(eta:ℝ))
      (algorithmThree xs hv f k s eps eta) :=
  producers_three _ (reference_correct n) xs hv f k s eps eta hf hk heps heta

end LightEFTSpanners.Raw
