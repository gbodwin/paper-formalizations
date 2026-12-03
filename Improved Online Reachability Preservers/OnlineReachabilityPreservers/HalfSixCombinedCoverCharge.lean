import OnlineReachabilityPreservers.HalfSixIntervalFrozenCover
import OnlineReachabilityPreservers.OppositePruningMatching

/-! Combine opposite-pruning covers with interval-triangle covers. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The continuous width-crop bound is monotone up to the original mass.
With a lower bound on the retained mass, pay the two actual integral
crop losses using the real estimate at the lower bound. -/
theorem rounded_width_charge_lt_of_mass_floor {n p M L K : ℕ} (hn : 0<n) (hp : 0<p)
    (dense : n≤M) (long : p≤M) (lower : L≤K) (upper : K≤M)
    (room : (frozenLowerPeelCharge n p M:ℝ) < (L:ℝ) -
      (L:ℝ)^2/(4*(((4*M/n)*n:ℕ):ℝ))-(L:ℝ)^2/(4*(((4*M/p)*p:ℕ):ℝ))) :
    quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M<K := by
  have mPos : 0<(M:ℝ) := Nat.cast_pos.mpr (hn.trans_le dense)
  have lo : (L:ℝ)≤K := by exact_mod_cast lower
  have hi : (K:ℝ)≤M := by exact_mod_cast upper
  have capacity {q : ℕ} (pos : 0<q) (fit : q≤M) : 3*M≤(4*M/q)*q := by
    have floor := four_average_width_product (M := M) pos
    omega
  have side {q : ℕ} (pos : 0<q) (fit : q≤M) :
      let A : ℝ := 4*(((4*M/q)*q:ℕ):ℝ)
      ((K^2/(4*((4*M/q)*q)):ℕ):ℝ)≤(L:ℝ)^2/A+((K:ℝ)-L)/2 := by
    let A : ℝ := 4*(((4*M/q)*q:ℕ):ℝ)
    have aBound : 12*(M:ℝ)≤A := by
      have fact : 3*(M:ℝ)≤(((4*M/q)*q:ℕ):ℝ) := by exact_mod_cast capacity pos fit
      dsimp only [A]
      linarith only [fact]
    have aPos : 0<A := by linarith only [mPos,aBound]
    have floorPart : ((K^2/(4*((4*M/q)*q)):ℕ):ℝ)≤(K:ℝ)^2/A := by
      apply (le_div_iff₀ aPos).mpr
      have paid := Nat.div_mul_le_self (K^2) (4*((4*M/q)*q))
      have realPaid : ((K^2/(4*((4*M/q)*q)):ℕ):ℝ)*((4*((4*M/q)*q):ℕ):ℝ)≤(K:ℝ)^2 := by
        exact_mod_cast paid
      simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using realPaid
    refine floorPart.trans ?_
    change (K:ℝ)^2/A≤(L:ℝ)^2/A+((K:ℝ)-L)/2
    apply (mul_le_mul_iff_right₀ aPos).mp
    rw [mul_comm A ((K:ℝ)^2/A),div_mul_cancel₀ _ aPos.ne',mul_add,
      mul_comm A ((L:ℝ)^2/A),div_mul_cancel₀ _ aPos.ne']
    have width : 0≤A/2-((K:ℝ)+L) := by linarith only [mPos,aBound,lo,hi]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) width]
  have vBound := side hn dense
  have pBound := side hp long
  have realRoom : ((quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M:ℕ):ℝ)<K := by
    simp only [quadraticWidthTrimCharge,Nat.cast_add]
    linarith only [vBound,pBound,room]
  exact_mod_cast realRoom

/-- The charge test with both actual crop denominators cleared. -/
def HalfSixCombinedCoverPaysCharge {n p : ℕ} (paths : Fin p → List (Fin n))
    (covers : Fin n → Finset (Fin p)) (deleted : Finset (Fin p×Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let L := M-((∑ v, (covers v).card)+(pieceIncidences (removeOppositeIntersections paths) univ ∩ deleted).card)
  let A := 4*((4*M/n)*n)
  let B := 4*((4*M/p)*p)
  frozenLowerPeelCharge n p M*A*B+L^2*(A+B)<L*A*B

/-- With positive budgets at most the starting mass, the integer test
is equivalent to the continuous charge test at `L`. -/
theorem rounded_width_lower_charge_iff_product_test {n p M L : ℕ}
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M) :
    let A := 4*((4*M/n)*n)
    let B := 4*((4*M/p)*p)
    (frozenLowerPeelCharge n p M:ℝ)<(L:ℝ)-
        (L:ℝ)^2/(A:ℝ)-(L:ℝ)^2/(B:ℝ) ↔
      frozenLowerPeelCharge n p M*A*B+L^2*(A+B)<L*A*B := by
  let A := 4*((4*M/n)*n)
  let B := 4*((4*M/p)*p)
  let C := frozenLowerPeelCharge n p M
  have aPos : 0<(A:ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (by decide) (Nat.mul_pos (four_average_width hn dense).1 hn))
  have bPos : 0<(B:ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (by decide) (Nat.mul_pos (four_average_width hp long).1 hp))
  let scale := (A:ℝ)*(B:ℝ)
  have positive : 0<scale := mul_pos aPos bPos
  have first : (L:ℝ)^2/A*scale=(L:ℝ)^2*B := by
    rw [show scale=(A:ℝ)*(B:ℝ) from rfl,← mul_assoc,div_mul_cancel₀ _ aPos.ne']
  have second : (L:ℝ)^2/B*scale=(L:ℝ)^2*A := by
    rw [show scale=(B:ℝ)*(A:ℝ) from mul_comm _ _,← mul_assoc,div_mul_cancel₀ _ bPos.ne']
  change (C:ℝ)<(L:ℝ)-(L:ℝ)^2/A-(L:ℝ)^2/B ↔ C*A*B+L^2*(A+B)<L*A*B
  have real : (C:ℝ)<(L:ℝ)-(L:ℝ)^2/A-(L:ℝ)^2/B ↔
      (C:ℝ)*A*B+(L:ℝ)^2*((A:ℝ)+B)<(L:ℝ)*A*B := by
    rw [← mul_lt_mul_iff_left₀ positive]
    change (C:ℝ)*scale < ((L:ℝ)-(L:ℝ)^2/A-(L:ℝ)^2/B)*scale ↔ _
    rw [sub_mul,sub_mul,first,second]
    dsimp only [scale]
    constructor <;> intro claim <;> nlinarith only [claim]
  rw [real]
  constructor <;> intro charge <;> exact_mod_cast charge

/-- Any strict integer surplus after the actual half-six width and
interval charges yields an original-average witness of mass at least `M/8`. -/
theorem regularization_list_frozen_half_six_of_positive_interval_cover_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (interval : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (room : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      quadraticWidthTrimCharge n p M (K-C)+frozenLowerPeelCharge n p M<K-C) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  have actual : quadraticWidthTrimCharge n p M (K-C)+frozenLowerPeelCharge n p M<K-C := room
  have paid : HalfSixIntervalCoverPaysRoundedPeel paths deleted M := by
    let cost := quadraticWidthTrimCharge n p M (K-C)+frozenLowerPeelCharge n p M
    change M+M*cost≤M*(K-C)
    calc
      _ = M*(cost+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt actual)
  obtain ⟨v,vFits,q,qFits,block,blockSimple,blockAllowed,kept,blockUpper,blockCaps⟩ :=
    regularization_list_frozen_half_six_of_interval_cover_rounded_peel paths simple free hn hp dense long
      deleted interval paid
  have massPos : 0 < ∑ i, (block i).length := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at kept
    exact (hn.trans_le dense).not_ge kept
  obtain ⟨i,_,nonempty⟩ := exists_ne_zero_of_sum_ne_zero massPos.ne'
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.pos_of_ne_zero nonempty))
  obtain ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,retained,cleanUpper,cleanCaps,_,_⟩ :=
    exists_frozen_caps_from_fitting_path_block (half := true) block blockSimple blockAllowed blockCaps
      (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt i.isLt) vFits qFits massPos blockUpper
  exact ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,retained,cleanUpper,cleanCaps⟩

/-- Pay for opposite pruning with reverse-partner covers, pay for the
interval-triangle cover, and use the remaining mass at the two exact
rounded widths to produce a half-six witness. -/
theorem regularization_list_frozen_half_six_of_combined_cover_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p)) (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (deleted : Finset (Fin p×Fin n))
    (interval : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (room : HalfSixCombinedCoverPaysCharge paths covers deleted) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let B := ∑ v, (covers v).card
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let L := M-(B+C)
  have keeps : M≤K+B := removeOppositeIntersections_mass_with_partner_covers paths simple free (by decide)
    covers covered
  have original : K≤M := sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have enough : L≤K-C := by omega
  have realRoom := (rounded_width_lower_charge_iff_product_test (L := L) hn hp dense long).mpr room
  have actual := rounded_width_charge_lt_of_mass_floor hn hp dense long enough ((Nat.sub_le K C).trans original)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using realRoom)
  exact regularization_list_frozen_half_six_of_positive_interval_cover_charge paths simple free hn hp dense long
    deleted interval actual

/-- The same combined charge test yields distinct nonempty output from
simple distinct nonempty input at half cutoff six. -/
theorem regularization_literal_frozen_half_six_of_combined_cover_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p)) (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (deleted : Finset (Fin p×Fin n))
    (interval : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (room : HalfSixCombinedCoverPaysCharge paths covers deleted) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_combined_cover_charge paths (fun i => (valid i).2)
        free hn hp dense long covers covered deleted interval room)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,retained,upper,caps⟩

private theorem rounded_width_loss_growth {M L K W : ℕ}
    (positive : 0<M) (capacity : 12*M≤W) (lower : L≤K) (upper : K≤M) :
    K^2/W ≤ L^2/W+(K-L+5)/6 := by
  let delta := K-L
  let steps := (delta+5)/6
  have deltaFits : delta≤6*steps := by dsimp [steps]; omega
  have add : L+delta=K := Nat.add_sub_of_le lower
  have expansion : K^2=L^2+delta*(K+L) := by rw [← add]; ring
  have wPos : 0<W := by omega
  have room : delta*(K+L)≤steps*W := calc
    _ ≤ delta*(2*M) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (6*steps)*(2*M) := Nat.mul_le_mul_right _ deltaFits
    _ = steps*(12*M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ capacity
  have fits : K^2<(L^2/W+steps+1)*W := calc
    _ = L^2+delta*(K+L) := expansion
    _ ≤ L^2+steps*W := Nat.add_le_add_left room _
    _ < W*(L^2/W+1)+steps*W := Nat.add_lt_add_right (Nat.lt_mul_div_succ _ wPos) _
    _ = _ := by ring
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul wPos).mpr fits)

/-- The lower endpoint and its immediate successor suffice to check
the strict charge on the entire integer interval. Both are necessary
when the successor lies in the interval. -/
theorem rounded_width_charge_iff_two_mass_checks {n p M L : ℕ}
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M) (fit : L≤M) :
    let C := frozenLowerPeelCharge n p M
    (quadraticWidthTrimCharge n p M L+C<L ∧
      (L<M → quadraticWidthTrimCharge n p M (L+1)+C<L+1)) ↔
    ∀ K, L≤K → K≤M → quadraticWidthTrimCharge n p M K+C<K := by
  dsimp only
  constructor
  · rintro ⟨first,next⟩ K lower upper
    by_cases equal : K=L
    · simpa only [equal] using first
    by_cases oneMore : K=L+1
    · simpa only [oneMore] using next (by omega)
    have gap : 2≤K-L := by omega
    have positive : 0<M := hn.trans_le dense
    have capacity {q : ℕ} (positive : 0<q) (fit : q≤M) : 12*M≤4*((4*M/q)*q) := by
      have floor := four_average_width_product (M := M) positive
      omega
    have vertices := rounded_width_loss_growth positive (capacity hn dense) lower upper
    have paths := rounded_width_loss_growth positive (capacity hp long) lower upper
    have loss : quadraticWidthTrimCharge n p M K≤quadraticWidthTrimCharge n p M L+(K-L) := by
      unfold quadraticWidthTrimCharge
      have steps : 2*((K-L+5)/6)≤K-L := by omega
      omega
    omega
  · intro every
    exact ⟨every L le_rfl fit,fun h => every (L+1) (by omega) (by omega)⟩

/-- The continuous product condition implies both exact integer checks. -/
theorem rounded_width_two_mass_checks_of_product_test {n p M L : ℕ}
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M) (fit : L≤M)
    (room : let A := 4*((4*M/n)*n)
      let B := 4*((4*M/p)*p)
      frozenLowerPeelCharge n p M*A*B+L^2*(A+B)<L*A*B) :
    let C := frozenLowerPeelCharge n p M
    quadraticWidthTrimCharge n p M L+C<L ∧
      (L<M → quadraticWidthTrimCharge n p M (L+1)+C<L+1) := by
  apply (rounded_width_charge_iff_two_mass_checks hn hp dense long fit).mpr
  intro K lower upper
  have realRoom := (rounded_width_lower_charge_iff_product_test (L := L) hn hp dense long).mpr room
  exact rounded_width_charge_lt_of_mass_floor hn hp dense long lower upper
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using realRoom)

/-- The exact two-point test at the predicted mass after both covers. -/
def HalfSixCombinedCoverPaysTwoChecks {n p : ℕ} (paths : Fin p → List (Fin n))
    (covers : Fin n → Finset (Fin p)) (deleted : Finset (Fin p×Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let L := M-((∑ v, (covers v).card)+(pieceIncidences (removeOppositeIntersections paths) univ ∩ deleted).card)
  let C := frozenLowerPeelCharge n p M
  quadraticWidthTrimCharge n p M L+C<L ∧
    (L<M → quadraticWidthTrimCharge n p M (L+1)+C<L+1)

/-- Check the exact integer charge at the lower mass bound and,
when it is below `M`, at its successor. -/
theorem regularization_list_frozen_half_six_of_combined_cover_two_checks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p)) (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (deleted : Finset (Fin p×Fin n))
    (interval : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (room : HalfSixCombinedCoverPaysTwoChecks paths covers deleted) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let B := ∑ v, (covers v).card
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let L := M-(B+C)
  have keeps : M≤K+B := removeOppositeIntersections_mass_with_partner_covers paths simple free (by decide)
    covers covered
  have original : K≤M := sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have enough : L≤K-C := by omega
  have every := (rounded_width_charge_iff_two_mass_checks hn hp dense long (show L≤M from Nat.sub_le _ _)).mp room
  exact regularization_list_frozen_half_six_of_positive_interval_cover_charge paths simple free hn hp dense long
    deleted interval (every (K-C) enough ((Nat.sub_le K C).trans original))

/-- The exact two-point test gives distinct nonempty witnesses within
the original budgets, for simple distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_combined_cover_two_checks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p)) (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (deleted : Finset (Fin p×Fin n))
    (interval : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (room : HalfSixCombinedCoverPaysTwoChecks paths covers deleted) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_combined_cover_two_checks paths (fun i => (valid i).2)
        free hn hp dense long covers covered deleted interval room)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,retained,upper,caps⟩

end OnlineReachabilityPreservers
