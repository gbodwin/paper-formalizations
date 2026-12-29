import AllOrders
import CutDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The conditional parts of Theorems 11 and 12. Only the stated ordinary
girth conjecture instance at the required integer order is an input. -/
namespace LightEFTSpanners.Density
open SimpleGraph Finset LightSpanners CorrectedCloud
attribute [local instance] Classical.propDecidable

def DenseInstance (m k : ℕ) (A : ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin m), LongCycles G (2*k+1) ∧
    A*(m:ℝ)*(m:ℝ)^((k:ℝ)⁻¹) ≤ (G.edgeFinset.card:ℝ)

theorem ordinary_to_extremal {m k : ℕ} {A eps : ℝ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (ha : 0 < A) (he : 0 < eps)
    (hsmall : eps ≤ 1/(k:ℝ)) (hp : DenseInstance m k A) :
    A/2*(m:ℝ)^((k:ℝ)⁻¹) ≤ extremalLightness m ((1+eps)*(2*(k:ℝ)-1)+1) := by
  let : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨G,hG,hd⟩ := hp
  obtain ⟨H,hH,hcyc,hsize⟩ := connected_even_gain G hG
  let w : Sym2 (Fin m) → ℝ := fun _ => 1
  obtain ⟨T,hTH,hT,hb⟩ := exists_bottleneck_spanning_tree H w hH
  have hmin := minimumSpanningTree_of_bottleneck hT hTH hb
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hep := (le_div_iff₀ (by positivity : (0:ℝ)<k)).mp hsmall
  let b := (1+eps)*(2*(k:ℝ)-1)+1
  have hb2 : 2 ≤ b := by unfold b; nlinarith
  have hbase : b < 2*(k:ℝ)+2 := by unfold b; nlinarith
  have hg : WeightedGirthAbove H w b := by
    intro v p hv e _
    rw [walkWeight_eq_length_of_unit w p (fun _ _ => rfl)]
    change b*1 < _
    rw [mul_one]
    exact hbase.trans_le (by exact_mod_cast hcyc v p hv)
  have hupper := corrected_lightness_le_extremal hmin (fun _ _ => zero_lt_one) hg hb2
    (by simpa using hm) (le_of_eq (Fintype.card_fin m))
  apply le_trans _ hupper
  rw [lightness,totalWeight_eq_card_mul H w 1 (fun _ _ => rfl),
      totalWeight_eq_card_mul T w 1 (fun _ _ => rfl),mul_one,mul_one]
  have hc : (T.edgeFinset.card:ℝ)+1 = m := by
    exact_mod_cast hT.card_edgeFinset.trans (Fintype.card_fin m)
  have hs : (G.edgeFinset.card:ℝ) ≤ 2*(H.edgeFinset.card:ℝ) := by exact_mod_cast hsize
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply (le_div_iff₀ (by linarith : 0 < (T.edgeFinset.card:ℝ))).mpr
  calc
    _ ≤ A/2*(m:ℝ)^((k:ℝ)⁻¹)*m := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (A*m*(m:ℝ)^((k:ℝ)⁻¹))/2 := by ring
    _ ≤ _ := by linarith

theorem floor_power {n f k : ℕ} {c : ℝ} (hc : 2 ≤ c) (hf : 1 ≤ f) (hk : 1 ≤ k)
    (hm : 2 ≤ ⌊(n:ℝ)/(c*f)⌋₊) :
    (n:ℝ)^((k:ℝ)⁻¹)/(f:ℝ)^((k:ℝ)⁻¹) ≤
      2*c*(⌊(n:ℝ)/(c*f)⌋₊:ℝ)^((k:ℝ)⁻¹) := by
  let m := ⌊(n:ℝ)/(c*f)⌋₊
  have hmp : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : (n:ℝ)/(c*f) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h : (n:ℝ)/f ≤ 2*c*m := by
    have hz := (div_lt_iff₀ (by positivity : (0:ℝ)<c*f)).mp hb
    apply (div_le_iff₀ (by positivity : (0:ℝ)<f)).mpr
    have hmul := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ 2*m by linarith)
      (show (0:ℝ) ≤ c*f by positivity)
    nlinarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk'
  rw [← Real.div_rpow (by positivity) (by positivity)]
  apply (Real.rpow_le_rpow (by positivity) h (by positivity)).trans
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*c) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) hi) (by positivity)

theorem conditional_11_12 {n f k : ℕ} {c eps A : ℝ} (hc : 2 ≤ c)
    (hf : 1 ≤ f) (hk : 1 ≤ k) (ha : 0 < A) (he : 0 < eps)
    (hsmall : eps ≤ 1/(k:ℝ)) (hm : 2 ≤ ⌊(n:ℝ)/(c*f)⌋₊)
    (hp : DenseInstance ⌊(n:ℝ)/(c*f)⌋₊ k A) :
    let t := (1+eps)*(2*(k:ℝ)-1)
    ∃ G : SimpleGraph (Fin n), ∃ W : Sym2 (Fin n) → ℝ,
      (∀e∈G.edgeSet,0<W e) ∧
      (∀H : SimpleGraph (Fin n), IsEFTSpanner G H W t f →
        ∀Q : SimpleGraph (Fin n), IsMinimumFTPreserver G Q W ⌊c*(f:ℝ)⌋₊ →
          A/(16*c^2)*((n:ℝ)^((k:ℝ)⁻¹)/(f:ℝ)^((k:ℝ)⁻¹)) ≤
            competitiveLightness H Q W) := by
  obtain ⟨G,W,hW,hbound⟩ := intro_lambda_all_orders (n:=n) hc hf hk he
  refine ⟨G,W,hW,?_⟩
  intro H hH Q hQ
  have hb := ordinary_to_extremal hm hk ha he hsmall hp
  apply le_trans _ (hbound H hH Q hQ)
  apply le_trans _ (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 4*c))
  have h := mul_le_mul_of_nonneg_left (floor_power hc hf hk hm) (by positivity : 0 ≤ A/(16*c^2))
  apply h.trans
  have hcp : 0 < c := by linarith
  apply le_of_eq
  field_simp
  ring

end LightEFTSpanners.Density
