import Threshold

/-! Theorems 21, 28 and 29 at all stretches t ≥ 1, on each legal run.
The list is processed tail first. It may omit the seed or include it.
Every minimum preserver and every tie ordering satisfying the paper are allowed. -/
namespace LightEFTSpanners.NativeWeighted
open Finset
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [Fintype E]
  {G : Graph V E} {w : E → ℝ≥0} {H : Finset E} {f q : ℕ} {t : ℝ≥0} {es : List E}

structure LegalRun (G : Graph V E) (w : E → ℝ≥0) (H : Finset E) (q : ℕ) (es : List E) : Prop where
  seed : IsConnectivityPreserver G (inputEdges G) H q
  optimum : totalWeight w H = minimumPreserverWeight G w (inputEdges G) q
  order : es.Pairwise (fun e d => w d ≤ w e)
  unique : es.Nodup
  full : H ∪ es.toFinset = inputEdges G

omit [Fintype V] in
theorem legalRun_exists (G : Graph V E) (w : E → ℝ≥0) (q : ℕ) :
    ∃ H es, LegalRun G w H q es := by
  obtain ⟨H,hH,hw,_⟩ := minimumPreserverWeight_attained G w (inputEdges G) q
  refine ⟨H,nativeInput G w,hH,hw,nativeInput_sorted G w,nativeInput_nodup G w,?_⟩
  ext e
  simp only [mem_union,List.mem_toFinset,mem_nativeInput]
  exact or_iff_right_of_imp (fun he => hH.1 he)

omit [Fintype V] in
theorem LegalRun.input (a : LegalRun G w H q es) : ∀ e ∈ es, e ∈ inputEdges G := by
  intro e he
  rw [← a.full]
  exact mem_union_right _ (List.mem_toFinset.mpr he)

omit [Fintype V] in
theorem LegalRun.output (a : LegalRun G w H q es) (ht : 1 ≤ t) (f : ℕ) :
    IsEFTSpanner G w (inputEdges G) (nativeGreedy G w t f H es) f t := by
  rw [← a.full]
  exact nativeGreedy_sound G w t ht f H es

theorem LegalRun.charge (a : LegalRun G w H q es) (ht : 1 ≤ t) (hf : 0 < f)
    (h : ℕ) (hh : 0 < h) (hc : 2*f+h ≤ q+1) :
    (totalWeight w (nativeGreedy G w t f H es) : ℝ) ≤
      (1 + 8*(f:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)/(h:ℝ)) *
        (minimumPreserverWeight G w (inputEdges G) q : ℝ) := by
  obtain ⟨T,hb⟩ := exists_seed_forest_budget G w H q a.seed
  obtain ⟨block,hblock,_⟩ := exists_traced_blockers G w t f H es a.order
  let U := nativeGreedy G w t f H es \ H
  have cap : ∀ e ∈ U, (block e).card ≤ f := fun e he => (hblock.sampling e he).1
  have hcharge := boundary_native_residual_candidate_charge hb t (by linarith)
    f f h f hf hc es a.unique a.order a.seed.1 a.input U Subset.rfl block hblock
    (fun e he => (card_le_card inter_subset_left).trans (cap e he))
    (fun e he => (card_le_card sdiff_subset).trans (cap e he))
  have hs : (totalWeight w U:ℝ) + (totalWeight w H:ℝ) =
      (totalWeight w (nativeGreedy G w t f H es):ℝ) := by
    have hsum : totalWeight w U + totalWeight w H = totalWeight w (nativeGreedy G w t f H es) :=
      sum_sdiff (nativeGreedy_seed_subset G w t f H es)
    exact_mod_cast hsum
  rw [← a.optimum,← hs]
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  rw [add_mul,one_mul,add_comm (totalWeight w H:ℝ),div_mul_eq_mul_div]
  exact add_le_add_left ((le_div_iff₀ hh').mpr (by rw [mul_comm]; exact hcharge)) _

theorem theorem21 (a : LegalRun G w H (2*f) es) (ht : 1 ≤ t) (hf : 0 < f) :
    IsEFTSpanner G w (inputEdges G) (nativeGreedy G w t f H es) f t ∧
    (totalWeight w (nativeGreedy G w t f H es) : ℝ) ≤
      (1 + 8*(f:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)) *
        (minimumPreserverWeight G w (inputEdges G) (2*f) : ℝ) := by
  exact ⟨a.output ht f,by simpa using a.charge ht hf 1 (by decide) le_rfl⟩

theorem theorem28 {eta : ℝ} (he : 0 < eta)
    (a : LegalRun G w H ⌊(2+eta)*(f:ℝ)⌋₊ es) (ht : 1 ≤ t) (hf : 0 < f) :
    IsEFTSpanner G w (inputEdges G) (nativeGreedy G w t f H es) f t ∧
    (totalWeight w (nativeGreedy G w t f H es) : ℝ) ≤
      (1 + 8*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)/eta) *
        (minimumPreserverWeight G w (inputEdges G) ⌊(2+eta)*(f:ℝ)⌋₊ : ℝ) := by
  have hc : 2*f+(⌊eta*(f:ℝ)⌋₊+1) ≤ ⌊(2+eta)*(f:ℝ)⌋₊+1 := by
    rw [rounded_fault_budget f he.le]; omega
  have hL := corrected_extremalLightness_nonneg (Fintype.card V)
    (show (2:ℝ) ≤ ((t+1:ℝ≥0):ℝ) by exact_mod_cast (show 2 ≤ t+1 by linarith))
  refine ⟨a.output ht f,(a.charge ht hf _ (by positivity) hc).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (rounded_charging_le f he (by positivity)) (NNReal.coe_nonneg _)

theorem theorem29 (a : LegalRun G w H (2*f) es) (ht : 1 ≤ t) (hf : 0 < f) :
    IsEFTSpanner G w (inputEdges G) (nativeGreedy G w t f H es) f t ∧
    (totalWeight w (nativeGreedy G w t f H es) : ℝ) ≤
      (1 + 16*(Nat.sqrt f:ℝ)*(extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)+1)) *
        (minimumPreserverWeight G w (inputEdges G) (2*f) : ℝ) := by
  obtain ⟨T,hb⟩ := exists_seed_forest_budget G w H (2*f) a.seed
  obtain ⟨hr,hrf,hfr⟩ := native_sqrt_parameters f hf
  have hcharge := boundary_native_heavy_light_candidate_bound hb t (by linarith) hf
    (Nat.sqrt f) hr hrf hfr es a.unique a.order a.seed.1 a.input
  have hs : totalWeight w (nativeGreedy G w t f H es \ H) + totalWeight w H =
      totalWeight w (nativeGreedy G w t f H es) := sum_sdiff (nativeGreedy_seed_subset G w t f H es)
  refine ⟨a.output ht f,?_⟩
  rw [← a.optimum,← hs,NNReal.coe_add,add_mul,one_mul,add_comm (totalWeight w H:ℝ)]
  exact add_le_add_left hcharge _

end LightEFTSpanners.NativeWeighted
