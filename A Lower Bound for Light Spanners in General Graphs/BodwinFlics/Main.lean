import BodwinFlics.SourceFamily
import BodwinFlics.Parameters
import BodwinFlics.Construction
import BodwinFlics.Weighted
import BodwinFlics.Nonintegral

/-! §§1–2.4. Fixed k ≥ 2 and the girth conjecture at k−1 give the
lightness lower bound for every sufficiently large output order. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

set_option maxHeartbeats 1000000 in
theorem girth_construction (hk : 2 ≤ k) (hg : GC (k-1)) : GirthFamily k := by
  obtain ⟨C,hC,t₀,ht₀,hfamily⟩ := lemma10_family (by omega : 1 ≤ k-1) hg
  let S := chordFactor k C
  let K := sizeFactor k C
  let L := 2*k-1
  let U := K * 2^L
  have hK : 1 ≤ K := sizeFactor_pos hk hC
  have hS : 2*k < S := chordFactor_gt k C
  have hS' : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hU : 0 < (U:ℝ) := by unfold U; positivity
  have hSpos : 0 < (S:ℝ) := by linarith
  refine ⟨max ((S:ℝ)^L) (U:ℝ), (U:ℝ)*S*(2*U)^k,lt_max_of_lt_right hU,
    by positivity, max (K*t₀^L) (4*k+1),fun N hN => ?_⟩
  obtain ⟨t,ht,hsize,hub⟩ := integral_bracket (by unfold L; omega : 1 ≤ L)
    hK ht₀ (le_trans (le_max_left _ _) hN)
  have ht' : 0 < t := by omega
  have hN' : 4*k < N := by omega
  have hs : 2*k < S*t := hS.trans_le (Nat.le_mul_of_pos_right _ ht')
  obtain ⟨m,hm,F,_,hgF,hdeg,he,_,_⟩ := hfamily t ht
  rw [show 2*(k-1)+1 = 2*k-1 by omega] at hgF
  have hc : 4*(k*(S*t))*m ≤ N := (capacity_param hk hm).trans hsize
  obtain ⟨X,hw,hbound⟩ := finite_construction F hk hs hgF (fun i => (hdeg i).2)
    (by omega : 3 ≤ N) (small_threshold hs hN') (cutoff_param hk hm) hc
  have hlow : (t:ℝ)^L ≤ N := by
    exact_mod_cast (show t^L ≤ N from (Nat.le_mul_of_pos_left _ hK).trans hsize)
  have hhigh : (N:ℝ) ≤ (U:ℝ)*(t:ℝ)^L := by
    exact_mod_cast (show N ≤ U*t^L from hub)
  have hst : (2:ℝ) < S*(t:ℝ) := by exact_mod_cast (show 2 < S*t by omega)
  have htr : (0:ℝ) < t := by exact_mod_cast ht'
  refine ⟨((S:ℝ)*t)⁻¹,X,integral_scale hS' htr hst hlow hhigh,?_,?_⟩
  · unfold threshold at hw
    rw [Nat.cast_mul] at hw
    exact hw
  · apply light_from_parameters hk hS' hU htr (X.ratio_nonneg _) hhigh
    have hedges : ((t:ℝ)^2)^k ≤ F.edgeFinset.card := by
      exact_mod_cast (density_param hk hC t).trans he
    rw [Nat.cast_mul] at hbound
    exact (mul_le_mul_of_nonneg_right hedges (by positivity)).trans hbound

/-- Theorem 4. The instance of the girth conjecture is at k−1. -/
theorem theorem4 (hk : 2 ≤ k) (hg : GC (k-1)) : LowerFamily k :=
  lower_of_girth (girth_construction hk hg)

/-- Corollary 5, in the standard asymptotic sense of Ω. -/
theorem corollary5 (hk : 2 ≤ k) (hg : GC (k-1)) : FixedStretch k :=
  corollary5_of_lower hk (theorem4 hk hg)

/-- The special case of stretch three needs only the clique base case. -/
theorem three_spanners :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ X : Input n, ∀ H, IsSpanner X.G H X.w 3 →
        (n:ℝ)^2 ≤ C * X.ratio H ^ 3 :=
  three_spanners_of_reduction (girth_construction (k := 2) le_rfl)

/-- Corollary 8, strict comparison. The case g = 4 already suffices. -/
theorem corollary8_strict : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ StrictMax n 4 :=
  corollary8_strict_of_reduction (girth_construction (k := 2) le_rfl)

/-- Both proposed strengthenings fail. Neither statement settles the
original conjecture about equality at integer girth. -/
theorem corollary8 :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ StrictMax n 4) ∧
    ((∃ X : Input 8, Exact X (9/2)) ∧ ¬ ExactMax 8 (9/2)) :=
  ⟨corollary8_strict,corollary8_nonintegral⟩

end BodwinFlics
