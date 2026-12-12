import OnlineReachabilityPreservers.HalfSixWidthPair

/-! Choose a common width with bounded capacity relative to the retained mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p t M : ℕ}

private theorem charged_choice (u : Fin p → Fin t ⊕ Fin t) (C D : Fin p → ℕ)
    (ht : 0 < t) (positive : 0 < M) (cover : M ≤ 40*∑ i, C i)
    (room : (∑ i, D i) ≤ 8*M) :
    ∃ j, M ≤ 320*t*(∑ i, if u i = j then C i else 0) ∧
      (∑ i, if u i = j then D i else 0) ≤ 640*(∑ i, if u i = j then C i else 0) := by
  let val (f : Fin p → ℕ) (j : Fin t ⊕ Fin t) := ∑ i, if u i = j then f i else 0
  have total (f : Fin p → ℕ) : (∑ j, val f j) = ∑ i, f i := by
    unfold val
    rw [sum_comm]
    simp
  by_contra bad
  have each (j) : 640*(320*t*val C j) ≤ 640*M + 320*t*val D j := by
    by_cases h : M ≤ 320*t*val C j
    · have le : val D j > 640*val C j := lt_of_not_ge fun e => bad ⟨j,h,e⟩
      rw [mul_left_comm 640]
      exact (Nat.mul_le_mul_left _ le.le).trans (Nat.le_add_left ..)
    omega
  have all := sum_le_sum (s := univ) fun j _ => each j
  rw [← mul_sum,← mul_sum,total,sum_add_distrib,sum_const,← mul_sum,total,
    card_univ,Fintype.card_sum,Fintype.card_fin,smul_eq_mul] at all
  have lt := Nat.mul_lt_mul_of_pos_left positive ht
  have high := Nat.mul_le_mul_left t room
  have low := Nat.mul_le_mul_left t cover
  simp only [mul_zero] at lt
  rw [mul_left_comm t] at high low
  rw [mul_assoc 320, mul_assoc 320,add_mul,mul_left_comm t 640] at all
  omega

/-- The overhead is now bounded relative to the target mass at the
chosen width. This avoids sampling across a growing range of lengths. -/
theorem halfSix_charged_selection_local (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (hp : 0 < p) (long : p ≤ M)
    (lower : M ≤ 10*∑ i, (rows i).length) (upper : (∑ i, (rows i).length) ≤ M)
    (ht : 0 < t) (size : ∀ i, (rows i).length/(M/p) < 2^(t*t)) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ,
      M ≤ 320*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, ChargedRowPack rows i W (m i) (c i) := by
  let L := M/p
  let d (i : Fin p) := (rows i).length
  have pos : 0 < L := Nat.div_pos long hp
  choose u C F cover coarse fine using fun i =>
    halfSix_width_pair_local (simple i) free unique safe pos ht (size i)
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
  exact ChargedRowPack.empty ..

/-- The overhead is now bounded relative to the target mass at the
chosen width. This avoids sampling across a growing range of lengths. -/
theorem halfSix_charged_selection (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (hp : 0 < p) (long : p ≤ M)
    (lower : M ≤ 10*∑ i, (rows i).length) (upper : (∑ i, (rows i).length) ≤ M)
    (ht : 0 < t) (size : n/(M/p) < 2^(t*t)) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ,
      M ≤ 320*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, ChargedRowPack rows i W (m i) (c i) := by
  refine halfSix_charged_selection_local rows simple free unique safe hp long lower upper ht ?_
  intro i
  have len : (rows i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    simpa using card_le_univ (rows i).toFinset
  exact (Nat.div_le_div_right len).trans_lt size

end OnlineReachabilityPreservers
