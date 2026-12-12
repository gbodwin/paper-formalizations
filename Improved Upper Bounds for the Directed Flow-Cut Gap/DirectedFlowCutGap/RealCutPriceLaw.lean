import DirectedFlowCutGap.BidirectedPriceGuarantee

/-! A necessary all-price condition for short uniform lists of cuts,
with arbitrary nonnegative real targets. -/
namespace DirectedFlowCutGap.RealCutPriceLaw
open ShortListPrices (freq affordable)
variable {E : Type} [DecidableEq E] [Fintype E]

def Feasible (P : Finset E → Prop) (u : E → ℝ) (k : ℕ) : Prop :=
  ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → ∃ X, P X ∧
    (∀ e ∈ X, (k : ℝ)⁻¹ ≤ u e) ∧ (∑ e ∈ X, c e) ≤ mwPotential u c

theorem necessary {P : Finset E → Prop} {u : E → ℝ} {k : ℕ} {L : List (Finset E)}
    (pos : 0 < L.length) (short : L.length ≤ k) (good : ∀ X ∈ L, P X)
    (law : ∀ e, freq L e ≤ u e) : Feasible P u k := by
  intro c hc
  obtain ⟨X,member,cost⟩ := affordable pos u c hc law
  refine ⟨X,good X member,?_,cost⟩
  intro e used
  have count : 0 < L.countP (fun Y => decide (e ∈ Y)) :=
    List.countP_pos_iff.mpr ⟨X,member,decide_eq_true used⟩
  have hp : 0 < (L.length : ℝ) := Nat.cast_pos.mpr pos
  refine (inv_anti₀ hp (Nat.cast_le.mpr short)).trans (le_trans ?_ (law e))
  rw [freq,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) hp.le

noncomputable def kept (u : E → ℝ) (k : ℕ) (e : E) :=
  if (k : ℝ)⁻¹ ≤ u e then min 1 (u e) else 0

omit [Fintype E] [DecidableEq E] in
theorem bounds {u : E → ℝ} {k : ℕ} (hk : 0 < k) (hu : ∀ e, 0 ≤ u e) (e : E) :
    0 ≤ kept u k e ∧ kept u k e ≤ u e ∧ kept u k e ≤ 1 ∧
    (0 < kept u k e → (k : ℝ)⁻¹ ≤ kept u k e) := by
  have one : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  unfold kept
  split
  · rename_i h
    exact ⟨le_min zero_le_one (hu e),min_le_right ..,min_le_left ..,fun _ => le_min one h⟩
  · exact ⟨le_rfl,hu e,zero_le_one,fun h => (lt_irrefl _ h).elim⟩

omit [DecidableEq E] in
theorem truncate {P : Finset E → Prop} {u : E → ℝ} {k : ℕ} (ok : Feasible P u k)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ X, P X ∧ (∑ e ∈ X, c e) ≤ mwPotential (kept u k) c := by
  let low (e : E) := if (k : ℝ)⁻¹ ≤ u e ∧ u e ≤ 1 then c e else 0
  let large (e : E) := if (k : ℝ)⁻¹ ≤ u e ∧ 1 < u e then c e else 0
  obtain ⟨X,hX,allowed,price⟩ := ok low (fun e => by unfold low; split <;> simp [hc])
  refine ⟨X,hX,?_⟩
  calc
    _ = (∑ e ∈ X,low e) + ∑ e ∈ X,large e := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e member
      rcases le_or_gt (u e) 1 with small|big
      · simp [low,large,allowed e member,small,not_lt.mpr small]
      · simp [low,large,allowed e member,big,not_le.mpr big]
    _ ≤ mwPotential u low + ∑ e,large e :=
      add_le_add price (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => by unfold large; split <;> simp [hc]))
    _ = mwPotential (kept u k) c := by
      rw [mwPotential,mwPotential,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases enough : (k : ℝ)⁻¹ ≤ u e
      · rcases le_or_gt (u e) 1 with small|big
        · simp [low,large,kept,enough,small,not_lt.mpr small]
        · simp [low,large,kept,enough,big,not_le.mpr big,min_eq_left big.le]
      · simp [low,large,kept,enough]

end DirectedFlowCutGap.RealCutPriceLaw
