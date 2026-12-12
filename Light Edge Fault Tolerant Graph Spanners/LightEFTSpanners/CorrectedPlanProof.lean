import LightEFTSpanners.CorrectedWordPlan

/-! Joint output and measured bounds, including rejected tapes and
the deterministic large-budget branch. The producer hypotheses concern
only graph properties. The controller charge excludes producer work. -/
namespace LightEFTSpanners.Raw
open SimpleGraph LightSpanners FiniteProbability Fair Hosts StoredForestHosts CorrectedRuntime
variable {n : ℕ}

def Success (xs : List (Row n)) (R : SimpleGraph (Fin n)) (f k s : ℕ)
    (eps : ℚ) (L : ℝ) (z : Result n) : Prop :=
  Valid z.rows ∧ z.rows.Sublist xs ∧
  IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) f ∧
  competitiveLightness (graph z.rows) R (realWeight xs) ≤ L ∧
  z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
  z.loops ≤ 1+xs.length*(n*n*(reps n (s+1)*(distanceBudget n+2)+5)+4)

def Guarantee (xs : List (Row n)) (q f k s : ℕ) (eps : ℚ) (L : ℝ) (p : Plan n) : Prop :=
  introStretch eps k ≤ (1+2*eps)*(2*k-1) ∧
  p.bits ≤ bitBound n xs.length s ∧
  ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    p.failure (Success xs R f k s eps L) ≤ ((n:ℝ)^s)⁻¹

theorem threshold {eps : ℚ} {k : ℕ} (heps : 0 < eps) (hk : 0 < k) :
    1 ≤ introStretch eps k ∧ 2 < (1+(eps:ℝ))*(2*k) := by
  have hkQ : (1:ℚ) ≤ k := by exact_mod_cast hk
  have h : (2:ℚ) < (1+eps)*(2*k) := by nlinarith
  exact ⟨by unfold introStretch; linarith,by exact_mod_cast h⟩

theorem deterministic_success (xs : List (Row n)) (hv : Valid xs)
    (q f k s : ℕ) (eps : ℚ) (L : ℝ) (hn : n ≤ q+2)
    (ht : 1 ≤ introStretch eps k) (hL : 1 ≤ L) :
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (deterministic xs).failure (Success xs R f k s eps L) ≤ ((n:ℝ)^s)⁻¹ := by
  obtain ⟨hsp,R,hr,_,hw⟩ := saturated_run xs hv q f hn _ ht
  have hg : Success xs R f k s eps L ⟨xs,0,0,0⟩ :=
    ⟨hv,List.Sublist.refl _,hsp,hw.trans hL,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨R,hr,?_⟩
  simp only [Plan.failure,deterministic,Law.prob,ne_eq,not_true_eq_false,hg,
    or_self,ite_false,Finset.sum_const_zero]
  positivity

set_option maxHeartbeats 800000 in
theorem Producers.guarantee (p : Producers n) (hp : p.Correct)
    (xs : List (Row n)) (hv : Valid xs) (q f h k s : ℕ) (eps : ℚ) (L : ℝ)
    (hbudget : 2*f+h ≤ q+1) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (hL : 2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ≤ L) :
    Guarantee xs q f k s eps L (p.plan xs hv q f h k s eps) := by
  refine ⟨introStretch_le_twice heps.le hk,plan_bits p xs hv q f h k s eps hbudget,?_⟩
  unfold Producers.plan
  split
  · rename_i hn
    have he := extremalLightness_nonneg n (threshold heps hk).2
    apply deterministic_success xs hv q f k s eps L hn (threshold heps hk).1
    exact le_trans (le_trans (by norm_num : (1:ℝ) ≤ 2)
      (le_add_of_nonneg_right (by positivity))) hL
  · rename_i hn
    let z := p.seed xs q
    let es := p.forests xs z.1 q
    obtain ⟨hs,hpack⟩ := hp xs hv q (by omega)
    obtain ⟨R,hr,hg⟩ := controller_spec xs hv f h k s eps (by omega) hbudget hf hh hk heps
      z hs es hpack
    refine ⟨R,hr,?_⟩
    have hprob : (sampledPlan xs hv z es f h k s eps).failure
        (Good xs R f h k s (indices es).length eps) ≤ ((n:ℝ)^s)⁻¹ := hg
    apply le_trans _ hprob
    apply Plan.failure_mono
    intro a ha
    obtain ⟨hv',hsub,hsp,hw,hc,hprep,hloop⟩ := ha
    refine ⟨hv',hsub,hsp,hw.trans hL,hc,hprep,hloop.trans ?_⟩
    have hi : (indices es).length ≤ n*n :=
      (indices_length es).trans (Nat.mul_le_mul_right _ (by omega))
    gcongr

end LightEFTSpanners.Raw
