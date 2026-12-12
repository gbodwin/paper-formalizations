import OnlineReachabilityPreservers.HalfSixProfileBounds
import OnlineReachabilityPreservers.HalfSixRateCleaning

/-! How quickly can the half-six maximum rise as the row budget increases? -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M K q B : ℕ}

/-- Erase a common prefix length. The remaining nonempty suffixes use
at most q rows, and the cost depends on the ratio p/(q+1). -/
theorem HalfSixProfile.suffixes (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (mass : (∑ i, (rows i).length) ≤ M)
    (fit : p ≤ B*(q+1)) :
    ∃ D : ℕ, let S := univ.filter fun i => D < (rows i).length
      S.card ≤ q ∧ (∑ i, (rows i).length) ≤
        (∑ i ∈ S, ((rows i).drop D).length) + halfSixLevelLoss (Nat.log 2 (2*B))*K := by
  let s (d : ℕ) := univ.filter fun i => d < (rows i).length
  have someCut : ∃ d, (s d).card ≤ q := by
    refine ⟨n,?_⟩
    have empty : s n = ∅ := by
      ext i
      have bound : (rows i).length ≤ n := by simpa using (ss i).length_le_card
      simp [s,bound]
    simp [empty]
  let D := Nat.find someCut
  let A := ∑ i, min D (rows i).length
  have rich : (q+1)*D ≤ A := by
    by_cases zero : D = 0
    · simp [zero]
    have many : q < (s (D-1)).card :=
      lt_of_not_ge (Nat.find_min someCut (show D-1 < D by omega))
    calc
      _ ≤ (s (D-1)).card*D := Nat.mul_le_mul_right _ many
      _ = ∑ i ∈ s (D-1), min D (rows i).length := by
        rw [← smul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro i hi
        have := (mem_filter.mp hi).2
        exact (min_eq_left (by omega)).symm
      _ ≤ A := sum_le_sum_of_subset (subset_univ _)
  have pay := profile.occupancy rows ss free univ D B
  dsimp only at pay
  rw [card_univ,Fintype.card_fin,min_eq_right ((sum_le_sum
    (fun i _ => min_le_right D (rows i).length)).trans mass)] at pay
  refine ⟨D,Nat.find_spec someCut,?_⟩
  have cost := pay ((Nat.mul_le_mul_right D fit).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ rich))
  refine le_trans ?_ (Nat.add_le_add_left cost _)
  rw [show (∑ i ∈ s D, ((rows i).drop D).length) = ∑ i, ((rows i).drop D).length from
    sum_subset (subset_univ _) (by intro i hi h; simp [s] at h; simp [Nat.sub_eq_zero_of_le h])]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [List.length_drop]; omega

/-- Any upper bound at a smaller row budget extends to the original
one with an additive cost controlled by a single cleaned output. -/
theorem HalfSixProfile.budget (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (mass : (∑ i, (rows i).length) ≤ M)
    (fit : p ≤ B*(q+1)) :
    ∃ b ≤ q, ∃ part : Fin b → List (Fin n), (∀ i, (part i).Nodup) ∧
      HalfBridgeFree (Before part) 6 ∧
      (∑ i, (rows i).length) ≤ (∑ i, (part i).length) + halfSixLevelLoss (Nat.log 2 (2*B))*K := by
  obtain ⟨D,size,cost⟩ := profile.suffixes rows ss free mass fit
  let S := univ.filter fun i => D < (rows i).length
  let e := S.orderEmbOfFin rfl
  let cut (i : Fin p) := (rows i).drop D
  have ok : HalfBridgeFree (Before cut) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss (fun _ => List.drop_sublist ..) free
  refine ⟨S.card,size,cut ∘ e,fun i => (ss (e i)).drop,?_,?_⟩
  · intro k small bridge early
    exact ok small (bridge.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  have eq : (∑ i ∈ S, (cut i).length) = ∑ i, ((cut ∘ e) i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  rw [← eq]
  exact cost

open Filter Topology in
/-- The same profile gives a tradeoff at every positive integer scale with the limiting
Theorem 38 bound. The slack is uniform over all choices of t. -/
theorem halfSix_profile_tradeoff {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ {n p M K : ℕ}, HalfSixProfile n p M K →
        ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
        HalfBridgeFree (Before rows) 6 → (∑ i, (rows i).length) ≤ M →
        ∀ t : ℕ, 0 < t →
        (t:ℝ) * (∑ i, (rows i).length : ℕ) ≤
          c * (t*n + halfSixRate α (ε n) n p) +
          (t:ℝ) * (halfSixLevelLoss (Nat.log 2 (2*t^2))*K : ℕ) := by
  obtain ⟨ε,pos,lim,c,hc,bound⟩ := theorem38_list_limit.{0} ha hz
  refine ⟨ε,pos,lim,c,by linarith,?_⟩
  intro n p M K profile rows ss free mass t pt
  have fit : p ≤ t^2*(p/t^2+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < t^2)).mp (Nat.lt_succ_self _ ) |>.le
  obtain ⟨b,small,part,good,legal,cost⟩ := profile.budget rows ss free mass fit
  let W := ∑ i, (part i).length
  have four : HalfBridgeFree (Before part) 4 := fun _ h => legal (by omega)
  have est : (W:ℝ) ≤ c * halfSixRate α (ε n) n b := by
    simpa only [W,Nat.cast_sum,Fintype.card_fin,halfSixRate] using bound (Fin n) b part good four
  have shrink := halfSixRate_shrink (n := n) (ε := ε n) (q := b) (p := p) ha
    (show 1 ≤ (t:ℝ) by exact_mod_cast pt)
    (by exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < t^2)).mp small)
  have up : (t:ℝ)*W ≤ c * (t*n + halfSixRate α (ε n) n p) := by
    linarith only [mul_le_mul_of_nonneg_left est (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left shrink (show 0 ≤ c by linarith)]
  refine le_trans ?_ (add_le_add_left up _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cost) (Nat.cast_nonneg t)

open Filter Topology in
/-- The loss grows as a square root of the logarithm of the ratio
between the limiting upper bound and the actual positive mass. -/
theorem halfSix_profile_at_rate {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ {n p M K : ℕ}, HalfSixProfile n p M K → n ≤ K →
        ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
        HalfBridgeFree (Before rows) 6 →
        let A := ∑ i, (rows i).length
        0 < A → A ≤ M →
        let t := ⌈2*c*halfSixRate α (ε n) n p / A⌉₊ + 1
        (A:ℝ) ≤ 2 * (c + halfSixLevelLoss (Nat.log 2 (2*t^2))) * K := by
  obtain ⟨ε,pos,lim,c,hc,trade⟩ := halfSix_profile_tradeoff ha hz
  refine ⟨ε,pos,lim,c,hc,?_⟩
  intro n p M K profile base rows ss free A pa cap t
  have pt : 0 < t := Nat.succ_pos _
  have rate : 2*c*halfSixRate α (ε n) n p ≤ (t:ℝ)*A := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr pa : (0:ℝ) < A)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have est := trade profile rows ss free cap t pt
  change (t:ℝ)*A ≤ c*((t:ℝ)*n + halfSixRate α (ε n) n p) +
    (t:ℝ)*(halfSixLevelLoss (Nat.log 2 (2*t^2))*K : ℕ) at est
  rw [Nat.cast_mul] at est
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pt : (0:ℝ) < t)
  linarith only [est,rate,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr base : (n:ℝ) ≤ K) (by positivity : 0 ≤ c*t)]

end OnlineReachabilityPreservers
