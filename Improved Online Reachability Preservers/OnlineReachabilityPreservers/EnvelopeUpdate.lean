import OnlineReachabilityPreservers.LocalOnlineBound
import OnlineReachabilityPreservers.LocalOfflineBound

/-!
The two incidence updates with the paper's full parameter ranges.
The input and output quantify over all simple paths. The temporary
unique-intersection restriction belongs only to the sampling proofs.
-/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

universe u v

local notation "ListBefore" => SourceAudit.BeforeIn

/-- Uniform half-four estimate, including opposite intersections. -/
def HalfFourEnvelope (a b : ℝ) : Prop :=
  ∃ C ≥ 1, ∀ (V : Type u) (I : Type v) [LinearOrder V] [LinearOrder I] [Fintype V] [Fintype I]
    (paths : I → List V), (∀ i, (paths i).Nodup) → HalfBridgeFree (ListBefore paths) 4 →
      (∑ i, ((paths i).length : ℝ)) ≤ C * onlineRate a b (Fintype.card V) (Fintype.card I)

/-- Uniform full-four estimate, including opposite intersections. -/
def FullFourEnvelope (b : ℝ) : Prop :=
  ∃ C ≥ 1, ∀ (V : Type u) (I : Type v) [LinearOrder V] [LinearOrder I] [Fintype V] [Fintype I]
    (paths : I → List V), (∀ i, (paths i).Nodup) → BridgeFree (ListBefore paths) 4 →
      (∑ i, ((paths i).length : ℝ)) ≤ offlineRate b (Fintype.card V) (Fintype.card I) * C

/-- Prune in arrival order, then transfer the chosen sublists back to
the original ordered index type. Full exclusion is preserved when present. -/
theorem prune_ordered_indices {V : Type u} {I : Type v} [LinearOrder V] [LinearOrder I]
    [Fintype V] [Fintype I] {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    {k : ℕ} (large : 3 ≤ k) (free : HalfBridgeFree (ListBefore paths) k) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      HalfBridgeFree (ListBefore kept) k ∧
      (BridgeFree (ListBefore paths) k → BridgeFree (ListBefore kept) k) ∧
      (∑ i, ((paths i).length : ℝ)) ≤ 2 * ∑ i, ((kept i).length : ℝ) := by
  let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  let rows := paths ∘ e
  have si (i) : (rows i).Nodup := simple _
  have fr : HalfBridgeFree (ListBefore rows) k := by
    intro r hr b earlier
    exact free hr (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono earlier)
  let out := removeOppositeIntersections rows
  let kept := out ∘ e.symm
  refine ⟨kept, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [kept, out, rows, Function.comp_def] using removeOppositeIntersections_sublist rows (e.symm i)
  · intro i j x y ne
    exact removeOppositeIntersections_unique si fr (by omega) (e.symm.injective.ne ne)
  · intro r hr b earlier
    exact removeOppositeIntersections_halfFree si fr hr
      (b.mapPaths e.symm e.symm.injective (fun _ _ _ h => h)) (e.symm.strictMono earlier)
  · intro full r hr
    have full' : BridgeFree (ListBefore rows) k := fun _ hr =>
      ⟨fun b => (full hr).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
    exact ⟨fun b => (removeOppositeIntersections_fullFree si full' hr).false
      (b.mapPaths e.symm e.symm.injective (fun _ _ _ h => h))⟩
  · have mass : (∑ i, (rows i).length) ≤ 2 * ∑ i, (out i).length :=
      removeOppositeIntersections_mass si fr large
    have left : (∑ i, (rows i).length) = ∑ i, (paths i).length :=
      Equiv.sum_comp e.toEquiv (fun i => (paths i).length)
    have right : (∑ i, (kept i).length) = ∑ i, (out i).length :=
      Equiv.sum_comp e.symm.toEquiv (fun i => (out i).length)
    rw [left, ← right] at mass
    exact_mod_cast mass

/-- No extra hypothesis on the new exponent is needed in Lemma 37. -/
theorem lemma37_step_range {b : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 701/1000) :
    2/3 ≤ onlineExponentStep b ∧ onlineExponentStep b ≤ 701/1000 := by
  have sq := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have den : 0 < 11*b - 4*b^2 - 3 := by nlinarith
  unfold onlineExponentStep
  rw [le_div_iff₀ den, div_le_iff₀ den]
  constructor <;> nlinarith [sq_nonneg (b-2/3)]

/-- Lemma 37 for all the stated parameters and arbitrary local orders.
The estimate absorbs the auxiliary sampling term and has no log factor. -/
theorem lemma37_unrestricted {a b : ℝ} (ha : 8/11 - 1/1000 ≤ a) (ha' : a < 3/4)
    (hb : 2/3 ≤ b) (hb' : b ≤ 701/1000) (prior : HalfFourEnvelope.{u,v} a b) :
    HalfFourEnvelope.{u,v} ((2+b)/(3+b)) (onlineExponentStep b) := by
  obtain ⟨C, hC, input⟩ := prior
  have one : OnlineListIncidenceBound.{u,v} a b C := by
    intro V I _ _ _ _ paths simple _ free
    exact input V I paths simple free
  obtain ⟨lo, hi⟩ := lemma37_step_range hb hb'
  obtain ⟨B, hB, bound⟩ := lemma37_list_update hC (by linarith) ha' hb hb' lo hi one
  refine ⟨2*B, by linarith, ?_⟩
  intro V I _ _ _ _ paths simple free
  obtain ⟨kept, sub, unique, half, _, mass⟩ := prune_ordered_indices simple (by decide) free
  have retained := bound V I kept (fun i => (sub i).nodup (simple i))
    (fun ne => unique ne) half
  rw [mul_assoc]
  exact mass.trans (mul_le_mul_of_nonneg_left retained (by norm_num))

/-- On the upper part of the interval the new exponent decreases.
The mixed power can only grow, up to the additive path count. -/
theorem lemma42_upper_range {b n p : ℝ} (lo : 71/100 ≤ b) (hi : b ≤ 3/4)
    (hn : 0 < n) (hp : 0 < p) :
    offlineRate b n p ≤ offlineRate (offlineExponentStep b) n p := by
  have step : offlineExponentStep b ≤ b := by
    unfold offlineExponentStep
    rw [div_le_iff₀ (by linarith : 0 < 2*b+2)]
    nlinarith [sq_nonneg (b-71/100)]
  have mix := mixed_term_le step (by linarith) hn hp
  unfold offlineRate
  exact max_le_max le_rfl (max_le_max le_rfl (max_le mix (le_max_right _ _)))

/-- Lemma 42 with the corrected vertex exponent and full parameter range.
For the nontrivial update we need the prior bound only on systems with
unique intersections. The last step restores the entire input class. -/
theorem lemma42_unrestricted {b : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 3/4)
    (prior : FullFourEnvelope.{u,v} b) : FullFourEnvelope.{u,v} (offlineExponentStep b) := by
  obtain ⟨C, hC, input⟩ := prior
  rcases le_total b (71/100) with small | large
  · obtain ⟨R, hR, update⟩ := lemma42_list_update.{u,v}
    have one : OfflineListIncidenceBound.{u,v} b C := by
      intro V I _ _ _ _ paths simple _ free
      exact input V I paths simple free
    have bound := update lo small hC one
    let B := R*C^(1/2:ℝ)
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hR
      (Real.one_le_rpow hC (by norm_num))
    refine ⟨2*B, by linarith, ?_⟩
    intro V I _ _ _ _ paths simple free
    obtain ⟨kept, sub, unique, _, full, mass⟩ := prune_ordered_indices simple (by decide) free.halfFree
    have retained := bound V I kept (fun i => (sub i).nodup (simple i))
      (fun ne => unique ne) (full free)
    rw [mul_left_comm]
    exact mass.trans (mul_le_mul_of_nonneg_left retained (by norm_num))
  · refine ⟨C, hC, ?_⟩
    intro V I _ _ _ _ paths simple free
    have nc := zero_le_one.trans hC
    have nn : 0 ≤ offlineRate (offlineExponentStep b) (Fintype.card V) (Fintype.card I) :=
      (Nat.cast_nonneg _).trans (le_max_left _ _)
    rcases isEmpty_or_nonempty I with empty | populated
    · simpa using mul_nonneg nn nc
    rcases isEmpty_or_nonempty V with empty | populated'
    · have lengths (i : I) : (paths i).length = 0 := by
        rw [← List.toFinset_card_of_nodup (simple i)]
        exact Nat.eq_zero_of_le_zero ((card_le_univ _).trans (Fintype.card_eq_zero.le))
      simpa [lengths] using mul_nonneg nn nc
    exact (input V I paths simple free).trans (mul_le_mul_of_nonneg_right
      (lemma42_upper_range large hi (by positivity) (by positivity)) nc)

end OnlineReachabilityPreservers
