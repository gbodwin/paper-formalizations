import OnlineReachabilityPreservers.LarchIntegral

/-! When one deletion destroys several edges, all their original contributions can be counted. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
open intervalIntegral
variable {V : Type*} [DecidableEq V] {S T : Finset (Finset V)}

omit [DecidableEq V] in
theorem smaller (sub : T ⊆ S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    survival S t ≤ survival T t := by
  unfold survival
  refine prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) ?_
  exact fun _ _ _ => sub_le_self _ (pow_nonneg ht.1 _)

theorem cheaper (sub : T ⊆ S) (e : Finset V) : fee S e ≤ fee T e := by
  unfold fee
  apply integral_mono_on zero_le_one
    (((cont _).mul (continuous_id'.pow _)).intervalIntegrable _ _)
    (((cont _).mul (continuous_id'.pow _)).intervalIntegrable _ _)
  exact fun t ht => mul_le_mul_of_nonneg_right (smaller (erase_subset_erase _ sub) ht)
    (pow_nonneg ht.1 _)

theorem single {e : Finset V} (m : e ∈ S) : score S + fee S e = score (S.erase e) := by
  unfold score fee
  rw [← integral_add (g := fun t => survival (S.erase e) t * t ^ w e) ((cont S).intervalIntegrable _ _)
    (((cont _).mul (continuous_id'.pow _)).intervalIntegrable _ _)]
  refine integral_congr fun t _ => ?_
  unfold survival
  rw [← prod_erase_mul _ _ m]
  ring

theorem drop (sub : T ⊆ S) : score S + ∑ e ∈ S \ T, fee S e ≤ score T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S ⊆ T
    · rw [Subset.antisymm h sub]
      simp
    obtain ⟨e,he,off⟩ := not_subset.mp h
    have next := ih (S.erase e) (erase_ssubset he) (subset_erase.mpr ⟨sub,off⟩)
    have eq : (S \ T).erase e = S.erase e \ T := by ext; simp; tauto
    rw [← sum_erase_add _ _ (mem_sdiff.mpr ⟨he,off⟩),eq,add_comm _ (fee S e),
      ← add_assoc,single he]
    exact (add_le_add le_rfl (sum_le_sum fun i _ => cheaper (erase_subset _ _) i)).trans next

end OnlineReachabilityPreservers.Larch
