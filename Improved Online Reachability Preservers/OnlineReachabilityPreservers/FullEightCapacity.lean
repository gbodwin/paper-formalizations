import OnlineReachabilityPreservers.FullEightLandingWidth
import OnlineReachabilityPreservers.FullEightSplit
import OnlineReachabilityPreservers.FullCapacityTrim

/-! Common width selection and trimming without any half-exclusion hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p t : ℕ}

theorem landing_select (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) {f : Fin p → Fin n → ℕ} (ranked : EightRanked rows f)
    {M : ℕ} (hp : 0 < p) (long : p ≤ M)
    (total : (∑ i, (rows i).length) = M)
    (ht : 0 < t) (size : ∀ i, (rows i).length/(M/p) < 2^(t*t)) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ,
      M ≤ 320*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, LandingPack (rows i) (f i) W (m i) (c i) := by
  let L := M/p
  let d (i : Fin p) := (rows i).length
  have pos : 0 < L := Nat.div_pos long hp
  choose u C F cover coarse fine using fun i =>
    landing_width_pair (simple i) (ranked.1 i) pos ht (size i)
  have enough := sum_le_sum (s := univ) fun i _ => cover i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at enough
  by_cases good : (∑ i, (rows i).length) ≤ 2*(t*∑ i, F i)
  · refine ⟨L,le_rfl,F,fun i => 2*(d i/t),?_,?_,fine⟩
    · rw [mul_assoc]; omega
    · apply Nat.le_of_mul_le_mul_left _ ht
      rw [← mul_sum,mul_left_comm t 2,mul_left_comm t 640]
      have h : t*(∑ i, d i/t) ≤ ∑ i, (rows i).length := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => Nat.mul_div_le (d i) t
      omega
  let D (i : Fin p) := 4*(d i+L)
  have room : (∑ i, D i) ≤ 8*M := by
    unfold D d
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have : p*L ≤ M := Nat.mul_div_le M p
    omega
  obtain ⟨j,large,fit⟩ := charged_choice u C D ht (hp.trans_le long) (by omega) room
  refine ⟨halfSixWidth L j,halfSixWidth_ge L j,fun i => if u i = j then C i else 0,
    fun i => if u i = j then D i else 0,large,fit,?_⟩
  intro i
  by_cases e : u i = j
  · subst j
    simpa only [↓reduceIte] using coarse i
  simp only [e,↓reduceIte]
  exact LandingPack.empty ..

/-- Select a common length without a loss depending on the original
retention factor. The slot-to-mass ratio b controls the extra loss. -/
theorem fullEight_capacity_trim {J : Type*} [Fintype J] [LinearOrder J] {n p M W b r : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : BridgeFree (Before pieces) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (wide : M/p ≤ W) (pb : 0 < b) (room : Fintype.card J * W ≤ b*(∑ j, (pieces j).length))
    (cap : ∀ j, (pieces j).length ≤ W)
    (mass : M ≤ r * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ (16*(r*(4*b)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  exact full_capacity_trim pieces nd free hn hp dense long wide pb room cap mass upper

end OnlineReachabilityPreservers
