import OnlineReachabilityPreservers.CompatibleOutputPathCopies
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FrozenCappedRectangle

/-! Any positive peeling margin in a capped rectangle suffices for constant retention. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A capped rectangle whose mass strictly exceeds its peeling charge
supplies a positive frozen block. Repeat that block to retain at least
one eighth of the target mass, retaining both budgets and the cutoff. -/
theorem regularization_list_frozen_of_positive_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card <
      ((∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ):ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let charge : ℝ := (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card
  let raw := (∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ)
  let delta : ℝ := (raw:ℝ) - charge
  have slack : 0 < delta := sub_pos.mpr margin
  obtain ⟨retention,large⟩ := exists_nat_gt ((M:ℝ)/delta)
  have retPos : 0 < retention := Nat.cast_pos.mp ((div_nonneg (by positivity) slack.le).trans_lt large)
  have retR : 0 < (retention:ℝ) := Nat.cast_pos.mpr retPos
  have deltaGe : (M:ℝ)/retention ≤ delta := by
    apply (div_le_iff₀ retR).mpr
    exact ((div_lt_iff₀ slack).mp large).le.trans_eq (mul_comm _ _)
  have covers : (M:ℝ)/retention + (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card ≤
      ((∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ):ℝ) := by
    dsimp only [delta,raw,charge] at deltaGe
    linarith only [deltaGe]
  obtain ⟨v,vFits,q,qFits,block,blockSimple,blockAllowed,kept,blockUpper,blockCaps⟩ :=
    regularization_list_frozen_of_capped_rectangle pieces simple allowed hn hp dense long retPos
      length degree upper A B va pa covers
  have massPos : 0 < ∑ i, (block i).length := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at kept
    exact (hn.trans_le dense).not_ge kept
  have active : ∃ i, 0 < (block i).length := by
    by_contra! zero
    have all : (∑ i, (block i).length) = 0 := sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (zero i))
    exact massPos.ne' all
  obtain ⟨i,nonempty⟩ := active
  have qPos : 0 < q := Nat.zero_lt_of_lt i.isLt
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nonempty)
  have vPos : 0 < v := Nat.zero_lt_of_lt x.isLt
  obtain ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps,_,_⟩ :=
    exists_frozen_caps_from_fitting_path_block block blockSimple blockAllowed blockCaps vPos qPos
      vFits qFits massPos blockUpper
  exact ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps⟩


/-- A starting mean path length above four forces every witness row to
be nontrivial. The preserved half-two exclusion makes the rows distinct. -/
theorem regularization_list_frozen_distinct_of_positive_capped_rectangle {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {n p M cutoff : ℕ} {half : Bool}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half cutoff pieces)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (strict : 4*p < M) (two : 2 ≤ cutoff)
    (length : ∀ i, (pieces i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (A : Finset V) (B : Finset I) (va : A.card ≤ n) (pa : B.card ≤ p)
    (margin : (M:ℝ)/(4*(n:ℝ))*A.card + (M:ℝ)/(4*(p:ℝ))*B.card <
      ((∑ i ∈ B, ((pieces i).toFinset ∩ A).card : ℕ):ℝ)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half cutoff clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFits,q,qFits,clean,cleanSimple,cleanAllowed,retained,cleanUpper,caps⟩ :=
    regularization_list_frozen_of_positive_capped_rectangle pieces simple allowed hn hp dense (by omega)
      length degree upper A B va pa margin
  have one : (1:ℝ) < (M:ℝ)/(4*(p:ℝ)) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr hp))).mpr
    rw [one_mul]
    exact_mod_cast strict
  have longRows (i : Fin q) : 2 ≤ (clean i).length := by
    have ltLen : (1:ℝ) < (clean i).length := one.trans_le (caps.2 i).1
    have natural : 1 < (clean i).length := by exact_mod_cast ltLen
    exact Nat.succ_le_of_lt natural
  have halfFree : HalfBridgeFree (SourceAudit.BeforeIn clean) cutoff := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn clean) cutoff from cleanAllowed).halfFree
    · exact cleanAllowed
  have distinct : Function.Injective clean := nontrivial_halfFree_paths_injective cleanSimple longRows two halfFree
  have nonempty (i : Fin q) : clean i ≠ [] := List.length_pos_iff.mp (zero_lt_two.trans_le (longRows i))
  exact ⟨v,vFits,q,qFits,clean,distinct,nonempty,cleanSimple,cleanAllowed,retained,cleanUpper,caps⟩

end OnlineReachabilityPreservers
