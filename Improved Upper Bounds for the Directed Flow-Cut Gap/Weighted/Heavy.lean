import Weighted.Weight
namespace Directed.Weighted
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

@[instance_reducible]
def resDec (L : Finset V) : DecidableRel (residual G L) :=
  fun x y => by unfold residual; infer_instance

def heavy (c w : V → K) (r : K) (C : ℕ) : Plan (Finset V) :=
  let L := univ.filter (fun x => 1/(4*r) ≤ w x)
  letI := resDec G L
  (weight (residual G L) c (boosted w L) C).map (fun X => L ∪ X)

theorem heavy_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n) (low : n ≤ Fintype.card V)
    (up : budget (Fintype.card V) ≤ N) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    {r : K} (hr : 1 ≤ r) (hi : (Fintype.card V:K) ≤ r^3) :
    Good C n N (heavy G c w r C) (Cuts G w)
      (fun X => ∑ x ∈ X, c x ≤ bill c w * (48*A*r)) := by
  have hr0 := zero_lt_one.trans_le hr
  let L := univ.filter (fun x => 1 / (4*r) ≤ w x)
  have hl : ∀ x, x ∉ L → w x < 1/(4*r) :=
    fun x hx => lt_of_not_ge fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hu : ∀ x, 0 ≤ boosted w L x := by
    intro x
    unfold boosted
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hw x)
  have hsum : ∑ x, boosted w L x ≤ (Fintype.card V : K) / (2*r) := by
    calc
      _ ≤ ∑ _ : V, 2 * (1/(4*r)) := by
        apply sum_le_sum
        intro x _
        unfold boosted
        split
        · positivity
        next e => exact mul_le_mul_of_nonneg_left (hl x e).le (by norm_num)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  have small : (Fintype.card V:K)/(2*r) ≤ r^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let _ := resDec G L
  have z := weight_spec (residual G L) C cap hn low up hc hu hr0.le (hsum.trans small)
  unfold heavy
  apply Good.map (f:=fun X => L ∪ X) z
  · intro X hx
    have hq : 1/(4*r) ≤ (1:K)/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact heavy_correct hw (fun x e => (hl x e).le.trans hq) hx
  intro X _ hcost
  have a1 : (1:K) ≤ A := by exact_mod_cast (show 1 ≤ A by have := cap.1; omega)
  have eq : ∑ x ∈ L, c x = ∑ x, if x ∈ L then c x else 0 := by rw [sum_ite_mem,univ_inter]
  refine (union_bound hc L X).trans ((add_le_add le_rfl hcost).trans ?_)
  rw [eq,bill,bill,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h0 := mul_nonneg (hc x) (hw x)
  by_cases e : x ∈ L
  · have h1 := (div_le_iff₀ (show 0 < 4*r by positivity)).mp (mem_filter.mp e).2
    simp only [boosted,e,↓reduceIte,mul_zero,zero_mul,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by nlinarith : 4*r ≤ 48*A*r) h0)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (hc x) h1
  · simp only [boosted,e,↓reduceIte,zero_add]
    exact le_of_eq (by ring)

end Directed.Weighted
