import OnlineReachabilityPreservers.WindowPairScale

/-! Choose two candidate widths for every set of labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset
variable {p L g m c t : ℕ} {s u : Finset (Fin p)} {a b : Fin p → ℕ}

theorem short (a b : Fin p → ℕ) (pos : 0 < L) (ht : 0 < t)
    (small : s.card/L < 2^t) :
    ∃ j : Fin t ⊕ Fin t, Pack s a b (halfSixWidth L j) s.card (4*(s.card+L)) := by
  let v := Nat.log 2 (s.card/L)
  have hv : v < t := Nat.log_lt_of_lt_pow' ht.ne' small
  have low : L*2^v ≤ s.card+L := by
    by_cases h : s.card/L = 0
    · simp [v,h]
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 2 h)).trans (Nat.le_add_right ..)
  refine ⟨.inl ⟨v,hv⟩,Pack.single a b ?_ ?_⟩
  · change s.card ≤ L*2^(v+1)
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul pos).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s.card/L))).le
  change L*2^(v+1) ≤ 4*(s.card+L)
  rw [pow_succ,← mul_assoc]
  omega

theorem widths (order : Ordered s a b) (pos : 0 < L) (ht : 0 < t)
    (size : s.card/L < 2^(t*t)) :
    ∃ u : Fin t ⊕ Fin t, ∃ C F : ℕ,
      s.card ≤ 2*C + t*F ∧
      Pack s a b (halfSixWidth L u) C (4*(s.card+L)) ∧
      Pack s a b L F (2*(s.card/t)) := by
  obtain ⟨u,hu,limit,active⟩ := scale_index ht size
  by_cases zero : u = 0
  · subst u
    obtain ⟨w,pck⟩ := short (s:=s) a b pos ht (by simpa using limit)
    exact ⟨w,s.card,0,by omega,pck,Pack.empty ..⟩
  let W := L*2^(t*u)
  have pw : 0 < W := by unfold W; positivity
  have fits : W ≤ s.card := active.resolve_left zero
  let S := Ico (t*u) (t*u+t)
  let F (j : ℕ) := s.filter fun i => a i/L + 2^j ≤ b i/L ∧ b i/L < a i/L + 2*2^j
  let G (k : ℕ) := s.filter fun i => b i/W = a i/W + k
  obtain ⟨f,hf,fmax⟩ := exists_max_image S (fun k => (F k).card) (nonempty_Ico.mpr (by omega))
  obtain ⟨c,_,cmax⟩ := exists_max_image (range 2) (fun k => (G k).card)
    (nonempty_range_iff.mpr (by decide))
  refine ⟨.inr ⟨u,hu⟩,(G c).card,(F f).card,?_,?_,?_⟩
  · have cover : s ⊆ ((range 2).biUnion G) ∪ (S.biUnion F) := by
      intro i hi
      by_cases gap : a i/W + 2 ≤ b i/W
      · have le : b i/L < 2^(t*u+t) :=
          (Nat.div_le_div_right ((order i).2.trans (rank_le s i))).trans_lt limit
        obtain ⟨j,hj,band⟩ := far (a:=a) (b:=b) (i:=i) le gap
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,band⟩⟩)
      have bound : a i/W ≤ b i/W := Nat.div_le_div_right (order i).1
      exact mem_union_left _ (mem_biUnion.mpr ⟨b i/W-a i/W,mem_range.mpr (by omega),
        mem_filter.mpr ⟨hi,by omega⟩⟩)
    refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
    · exact card_biUnion_le.trans ((sum_le_sum cmax).trans_eq (by rw [sum_const,card_range,smul_eq_mul]))
    exact card_biUnion_le.trans ((sum_le_sum fmax).trans_eq (by simp [S,Nat.card_Ico]))
  · exact coarse (k:=c) order pw fits (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have tu : t ≤ t*u := Nat.le_mul_of_pos_right _ (by omega)
  have large : t ≤ 2^(t*u) :=
    (Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_right (by decide) tu)
  have gt : t ≤ 2^f := large.trans (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hf).1)
  exact fine order pos ht gt ((Nat.mul_le_mul_left L large).trans fits)
    (filter_subset ..) (fun _ h => (mem_filter.mp h).2)

end OnlineReachabilityPreservers.WindowPair
