import LightEFTSpanners.CorrectedFairBlocks
import Mathlib.Tactic.FieldSimp

/-! A fair b-bit word is uniform on the binary integers below 2^b.
Take the largest initial segment consisting of f equal consecutive
intervals. Select exactly the first interval and report the unused suffix
as failure. No residue-class bias or unbounded retry loop occurs. -/
namespace LightEFTSpanners.Fair
open Finset FiniteProbability

abbrev Word (b : ℕ) := Fin (2^b)

noncomputable def words (b : ℕ) : Law (Word b) where
  mass _ := (2^b:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

def toss (f b : ℕ) : Decoder (Word b) Bool :=
  let k := 2^b / f
  ⟨fun u => decide (u.val < f*k), fun u => decide (u.val < k)⟩

noncomputable def rate (f b : ℕ) : ℝ :=
  ((f*(2^b/f) : ℕ) : ℝ) / (2^b:ℝ)

noncomputable def coin (f : ℕ) (hf : 2 ≤ f) : Law Bool where
  mass a := if a then 1/(f:ℝ) else 1-1/(f:ℝ)
  nonneg a := by
    have h : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
    split
    · positivity
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)
  total := by simp

attribute [local instance] Classical.propDecidable

theorem below (b k : ℕ) (hk : k ≤ 2^b) :
    (words b).prob (fun u => u.val < k) = k/(2^b:ℝ) := by
  have hc : (univ.filter (fun u : Word b => u.val < k)).card = k := by
    refine Eq.trans ?_ (card_range k)
    apply card_bij (fun u _ => u.val)
    · intro u hu
      exact mem_range.mpr (mem_filter.mp hu).2
    · intro a _ c _ h
      exact Fin.ext h
    · intro i hi
      have h := mem_range.mp hi
      exact ⟨⟨i,h.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  unfold Law.prob
  trans ∑ _u ∈ univ.filter (fun u : Word b => u.val < k), (2^b:ℝ)⁻¹
  · rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : x.val < k <;> simp [h,words]
  · rw [sum_const,hc,nsmul_eq_mul,div_eq_mul_inv]

theorem rate_bounds (f b : ℕ) : 0 ≤ rate f b ∧ rate f b ≤ 1 := by
  unfold rate
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.mul_div_le (2^b) f)⟩

theorem rate_loss (f b : ℕ) (hf : 2 ≤ f) : 1-rate f b ≤ f/(2^b:ℝ) := by
  have hr : 2^b ≤ f * (2^b/f) + f := by
    have hm := Nat.mod_lt (2^b) (by omega : 0<f)
    have he := Nat.mod_add_div (2^b) f
    omega
  have hc : (2^b:ℝ) ≤ ((f * (2^b/f) : ℕ):ℝ) + f := by exact_mod_cast hr
  unfold rate
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith

theorem toss_simulates (f b : ℕ) (hf : 2 ≤ f) :
    Simulates (toss f b) (words b) (coin f hf) (rate f b) := by
  let k := 2^b/f
  have hk : k ≤ f*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ f by omega)
  have ha : f*k ≤ 2^b := Nat.mul_div_le _ _
  have ht : (words b).prob (fun x => (toss f b).ok x = true ∧
      (toss f b).value x = true) = rate f b * (1/(f:ℝ)) := by
    have he : (fun x => (toss f b).ok x = true ∧ (toss f b).value x = true) =
        (fun x : Word b => x.val < k) := by
      funext x
      simp only [toss,decide_eq_true_eq]
      exact propext ⟨And.right,fun h => ⟨h.trans_le hk,h⟩⟩
    rw [he,below b k (hk.trans ha)]
    change (k:ℝ)/(2^b:ℝ) = ((f*k:ℕ):ℝ)/(2^b:ℝ) * (1/(f:ℝ))
    have hf' : 0 < (f:ℝ) := by exact_mod_cast (by omega : 0 < f)
    push_cast
    field_simp
  intro y
  cases y with
  | true => exact ht
  | false =>
    have ha' : (words b).prob (fun x => (toss f b).ok x = true) = rate f b := by
      simpa only [toss,decide_eq_true_eq,rate,k] using below b (f*k) ha
    have hs : (words b).prob (fun x => (toss f b).ok x = true ∧
        (toss f b).value x = false) + (words b).prob (fun x => (toss f b).ok x = true ∧
        (toss f b).value x = true) = (words b).prob (fun x => (toss f b).ok x = true) := by
      unfold Law.prob
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      cases h : (toss f b).value u <;> simp [h]
    rw [ht,ha'] at hs
    change _ = rate f b * (1-1/(f:ℝ))
    linarith

end LightEFTSpanners.Fair
