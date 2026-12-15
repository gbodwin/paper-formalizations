import OnlineReachabilityPreservers.ZoneFrostCode

/-! The extra capacity for a large degree is at most twice the degree divided by the spacing factor. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
open RankSchedule (height)
theorem vacant (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ) (L B : ℕ) :
    Pack s a b L 0 B := by
  refine ⟨0,by simp,∅,empty_subset _,by simp,fun _ => 0,?_⟩
  simp [Separate]

theorem local_cost (pos : 0 < L) (ht : 0 < T)
    (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i) (c : Code q T) :
    let m := (group s a b L c).card
    Pack s a b (capacity c L) m (2*fee s L c + 2*m) := by
  classical
  cases c with
  | inl i =>
    by_cases h : height s L = i.val
    case neg =>
      simp only [group,Sum.elim_inl,h,↓reduceIte,card_empty]
      exact vacant ..
    simp only [group,fee,Sum.elim_inl,h,↓reduceIte,capacity,index]
    have low : L*2^i.val ≤ s.card+L := by
      rw [← h]
      by_cases zero : s.card/L = 0
      · simp [height,zero]
      rw [mul_comm]
      exact ((Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 2 zero)).trans (by omega)
    have high : s.card ≤ L*2^(i.val+1) := by
      rw [← h,mul_comm]
      exact ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by decide) (s.card/L))).le
    refine ⟨1,?_,s,Subset.rfl,Nat.le_mul_of_pos_left _ (by unfold Price;positivity),
      fun _ => 0,fun _ _ => Nat.zero_lt_one,fun j => (card_filter_le ..).trans high,?_,?_⟩
    · rw [pow_succ,one_mul,← mul_assoc]
      omega
    · exact fun _ _ _ _ _ _ _ _ _ => rfl
    · exact fun _ _ _ _ _ _ _ _ _ _ => rfl
  | inr c =>
    let u := s.filter (Fits s a b L c)
    let W := L*2^level c
    let G := 2^span q T
    change Pack s a b W u.card (2*(s.card/G)+2*u.card)
    by_cases live : u.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp live,card_empty]
      exact vacant ..
    obtain ⟨x,hx⟩ := live
    have all (i) (hi : i ∈ u) : Fits s a b L c i := (mem_filter.mp hi).2
    have enough := (all x hx).1
    have nonzero : s.card/L ≠ 0 := by
      have : 0 < span q T := by unfold span;positivity
      intro zero
      simp [height,zero] at enough
      omega
    have low : W ≤ s.card/G := by
      apply (Nat.le_div_iff_mul_le (by unfold G;positivity)).mpr
      unfold W G
      rw [mul_assoc,← pow_add,mul_comm]
      exact (Nat.le_div_iff_mul_le pos).mp ((Nat.pow_le_pow_right (by decide) enough).trans
        (Nat.pow_log_le_self 2 nonzero))
    obtain ⟨n,bound,out⟩ := pack (u:=u) (filter_subset ..) order top
      (by unfold W;positivity : 0 < W) (by unfold G;positivity : 0 < G) (by
        intro j
        have hit (i) (hi : i ∈ u) := (all i hi).2 j
        by_cases zero : (RankPrefix.atRank c.1 j).1.val = 0
        · exact .inl fun i hi => by simpa only [Match,zero,↓reduceIte] using hit i hi
        refine .inr ⟨height s L+1-(RankPrefix.atRank c.1 j).1.val-(level c+span q T),fun i hi => ?_⟩
        simpa only [Match,ite_eq_right zero] using hit i hi)
    exact ⟨n,by omega,out⟩

end OnlineReachabilityPreservers.RankMesh
