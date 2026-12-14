import OnlineReachabilityPreservers.DimensionCompare

/-! Lemma 39 at the printed half benchmark, with an explicit loss.
A single full-free family has output-average caps and all the estimates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real

theorem printed :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 4 ≤ k →
      (∃ rows : Family n p, LiteralHalf k rows) →
      ∃ H T, HalfMaximum n p k H ∧ Witness n p k T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*loss k n p*(T:ℝ) := by
  obtain ⟨K,hK,bound⟩ := combined
  refine ⟨K*9414,by linarith,?_⟩
  intro n p k hn hp four feasible
  obtain ⟨H,half,_,_⟩ := half_exists hp feasible
  obtain ⟨B,full,_,_⟩ := full_exists hn hp (if k ≤ 5 then k else p)
  obtain ⟨T,w,under,keep⟩ := Band.clean hn hp four half full
  refine ⟨H,T,half,w,under.trans (min_le_left ..),?_⟩
  have one := one_le_mul_of_one_le_of_one_le hK (loss_one hn hp four)
  have pos := zero_le_one.trans one
  have cmp : (H:ℝ) ≤ K*loss k n p*(min H B:ℕ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ pos]
    obtain ⟨rows,ok,rfl⟩ := half.1
    exact le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
      (bound hn hp four (fun h => ite_eq_left h) full rows (fun i => (ok.2.1 i).2) ok.2.2)
  have le : ((min H B:ℕ):ℝ) ≤ 9414*(T:ℝ) := by exact_mod_cast keep
  exact cmp.trans ((mul_le_mul_of_nonneg_left le pos).trans_eq (by ring))

theorem interval :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → n ≤ p → p ≤ n^2 → 4 ≤ k →
      (∃ rows : Family n p, LiteralHalf k rows) →
      ∃ H T, HalfMaximum n p k H ∧ Witness n p k T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*smooth n p*(T:ℝ) ∧
        ∀ h : ℕ, (H:ℝ) ≤ C*price n p h*(T:ℝ) := by
  obtain ⟨C,hC,est⟩ := printed
  refine ⟨C,hC,?_⟩
  intro n p k hn lo hi four feasible
  obtain ⟨H,T,half,w,under,le⟩ := est hn (hn.trans_le lo) four feasible
  rw [loss,ite_eq_left ⟨lo,hi⟩] at le
  have aux {r : ℝ} (fit : optimum n p ≤ r) : (H:ℝ) ≤ C*r*(T:ℝ) :=
    le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((min_le_right ..).trans fit) (zero_le_one.trans hC))
      (Nat.cast_nonneg _))
  have ok := optimal hn lo hi
  exact ⟨H,T,half,w,under,aux ok.2.1,fun h => aux (ok.2.2 h)⟩

end OnlineReachabilityPreservers.Comparison.Box
