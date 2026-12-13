import OnlineReachabilityPreservers.LateMoment

/-! The pieces kept for the moment estimate may be different on
each vertex sample. Sum the discarded incidences separately. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

theorem fee_mono {n a b x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (xy : x ≤ y)
    (ha : a ≤ 1) (hb : 0 ≤ b) : fee n a b x ≤ fee n a b y := by
  unfold fee
  exact max_le_max (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx xy (by linarith))
    (Real.rpow_nonneg hn _)) (max_le_max (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx xy hb)
      (Real.rpow_nonneg hn _)) xy)

variable {V I : Type*} [LinearOrder V] [LinearOrder I] [Fintype I]

theorem sample {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    (S : Finset V) (D : ℕ) (hD : 0 < D) {C a b : ℝ}
    (hC : 0 < C) (ha₀ : 1/2 ≤ a) (ha₁ : a < 3/4) (hb₀ : 1/2 < b) (hb₁ : b ≤ 1)
    (degree : ∀ u, (occurrences (fun i => (paths i).toFinset) u).card ≤ D)
    (input : ListInducedSizeBound paths C a b) :
    let n : ℝ := S.card
    let d : ℝ := D
    ∃ g : I → ℕ, (∀ i, g i ≤ ((paths i).toFinset ∩ S).card) ∧
      (∑ i, ((((paths i).toFinset ∩ S).card - g i : ℕ) : ℝ)) ≤ C*n ∧
      (∑ i, (g i : ℝ)^2) ≤ 4*C*d*n +
        (1/(3-4*a)+1)*C^(1/(2-2*a))*n^(3/2 : ℝ)*d^((3-4*a)/(2-2*a)) +
        (1/(2*b-1)+1)*C^(1/b)*n^(1/b)*d^((2*b-1)/b) := by
  intro n d
  have hb : 0 < b := by linarith
  by_cases empty : S = ∅
  · refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩
    simp [n,empty,Real.zero_rpow (inv_ne_zero hb.ne')]
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
  have hd : 0 < d := Nat.cast_pos.mpr hD
  let marks (i : I) := (paths i).toFinset
  let P (i : I) := marks i ∩ S
  have prior (J : Finset I) : (∑ i ∈ J, ((P i).card:ℝ)) ≤ C*max n (fee n a b J.card) := by
    have eq : (∑ i : J, ((restrictListPaths paths S J i).length : ℝ)) =
        ∑ i ∈ J, ((P i).card : ℝ) := by
      rw [← J.sum_coe_sort (fun i => ((P i).card:ℝ))]
      apply sum_congr rfl
      intro i _
      change ((restrictListPath (paths i.val) S).length : ℝ) = ((P i.val).card : ℝ)
      rw [restrictListPath_length (simple i.val)]
    rw [← eq]
    exact input S J
  obtain ⟨T,cheap,rest⟩ := discard _ hn.le hC.le ha₀ (by linarith) hb.le hb₁ prior
  let R (i : I) := if i ∈ T then ∅ else P i
  have sub (i) : R i ⊆ P i := by unfold R; split <;> simp
  refine ⟨fun i => (R i).card,fun i => card_le_card (sub i),?_,?_⟩
  · refine le_trans ?_ cheap
    conv_rhs => rw [← univ_inter T, ← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum
    intro i _
    change (((P i).card-(R i).card : ℕ):ℝ) ≤ _
    by_cases hi : i ∈ T <;> simp [R,hi]
  have mass : (∑ i, ((R i).card:ℝ)) ≤ n*d := by
    have bound := inducedPath_mass_le marks S D (fun v _ => degree v)
    simp only [inducedPath_card] at bound
    have h : (∑ i, (R i).card) ≤ S.card*D :=
      (sum_le_sum (fun i _ => card_le_card (sub i))).trans bound
    dsimp only [n,d]
    exact_mod_cast h
  have envelope (J : Finset I) :
      (∑ i ∈ J, ((R i).card:ℝ)) ≤ C*max d (fee n a b J.card) := by
    have eq : (∑ i ∈ J, ((R i).card:ℝ)) = ∑ i ∈ J \ T, ((P i).card:ℝ) := by
      rw [sdiff_eq_filter,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [R,hi]
    rw [eq]
    exact (rest (J \ T) (disjoint_left.mpr fun _ m z => (mem_sdiff.mp z).2 m)).trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (fee_mono hn.le (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by linarith) hb.le)) hC.le)
  have lengths (i) : ((R i).card:ℝ) ≤ n :=
    Nat.cast_le.mpr (card_le_card ((sub i).trans inter_subset_right))
  exact (moment R hn hd hn hC ha₀ ha₁ hb₀ hb₁ lengths mass envelope).trans_eq (by ring)

end OnlineReachabilityPreservers.Late
