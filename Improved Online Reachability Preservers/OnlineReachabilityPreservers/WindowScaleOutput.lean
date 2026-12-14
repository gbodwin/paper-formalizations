import OnlineReachabilityPreservers.WindowScaleBound

/-! One absolute constant in the comparison with the printed half
maximum. The four caps refer to the output, not the input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Band
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k H B : ℕ}

theorem clean (hn : 0 < n) (hp : 0 < p) (four : 4 ≤ k)
    (half : HalfMaximum n p k H) (full : FullMaximum n p (if k ≤ 5 then k else p) B) :
    ∃ T, Witness n p k T ∧ T ≤ min H B ∧ min H B ≤ 9414*T := by
  by_cases small : k ≤ 5
  · rw [ite_eq_left small] at full
    obtain ⟨T,w,under,keep⟩ := envelope hn hp (by omega) half full
    have val : fullFixedCutoffLoss k = 392 := ite_eq_left (by omega)
    rw [val] at keep
    exact ⟨T,w,under,by omega⟩
  rw [ite_eq_right small] at full
  obtain ⟨rows,ok,rfl⟩ := half.1
  obtain ⟨_,other,dense,long⟩ := half_exists hp ⟨rows,ok⟩
  obtain ⟨best,valid,rfl⟩ := other.1
  have cap := distinctPathCount_le_square rows ok.1 (fun i => (ok.2.1 i).1)
    (fun i => (ok.2.1 i).2) (by omega : 2 ≤ k) ok.2.2
  let M := min (mass rows) B
  have vn : n ≤ M := le_min (dense.trans (half.2 best valid))
    ((le_max_left ..).trans (full.dense hn hp))
  have rp : p ≤ M := le_min (long.trans (half.2 best valid))
    ((le_max_right ..).trans (full.dense hn hp))
  obtain ⟨part,nd,ok,total⟩ := full.cut (T:=M) (min_le_right ..)
  have all := bridgeFree_all_of_cutoff_ge_min ok (min_le_right ..)
  obtain ⟨v,hv,q,hq,out,inj,ne,simple,good,keep,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := false) (k := k)
      (retention := 523) (by omega) hn hp vn rp cap (by
        obtain ⟨a,ha,b,hb,w,sw,fw,high,low,c⟩ := regularization_list_output_average_full_all
          part nd all hn hp (vn.trans_eq total.symm) (rp.trans_eq total.symm)
        exact ⟨a,ha,b,hb,w,sw,fun d _ => fw d,total.symm.trans_le high,low.trans_eq total,c⟩)
  exact ⟨_,⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,simple i⟩,good,caps,rfl⟩,under,keep⟩

/-- One and the same cleaned family realizes all three loss estimates.
No restriction on the ratio of the two budgets. -/
theorem printed :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 4 ≤ k →
      (∃ rows : Family n p, LiteralHalf k rows) →
      ∃ H T, HalfMaximum n p k H ∧ Witness n p k T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*loss k n p*(T:ℝ) := by
  obtain ⟨K,hK,bound⟩ := indexed
  refine ⟨K*9414,by linarith,?_⟩
  intro n p k hn hp four feasible
  obtain ⟨H,half,_,_⟩ := half_exists hp feasible
  obtain ⟨B,full,_,_⟩ := full_exists hn hp (if k ≤ 5 then k else p)
  obtain ⟨T,w,under,keep⟩ := clean hn hp four half full
  refine ⟨H,T,half,w,under.trans (min_le_left ..),?_⟩
  have one := one_le_mul_of_one_le_of_one_le hK (unit hn hp four)
  have pos := zero_le_one.trans one
  have cmp : (H:ℝ) ≤ K*loss k n p*(min H B:ℕ) := by
    rw [Nat.cast_min,mul_min_of_nonneg _ _ pos]
    obtain ⟨rows,ok,rfl⟩ := half.1
    exact le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
      (bound hn hp four (fun h => ite_eq_left h) full rows (fun i => (ok.2.1 i).2) ok.2.2)
  have le : ((min H B:ℕ):ℝ) ≤ 9414*(T:ℝ) := by exact_mod_cast keep
  exact cmp.trans ((mul_le_mul_of_nonneg_left le pos).trans_eq (by ring))

end OnlineReachabilityPreservers.Comparison.Band
