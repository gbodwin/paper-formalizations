import OnlineReachabilityPreservers.HalfFiveRoundedLowerCaps

/-! Round both lower-cap removal charges to actual incidence counts. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

/-- If rows or vertices must have integer weights above `d` and `l`,
peeling them costs at most `d` and `l` per removed label. -/
theorem rectanglePaths_prune_integer {V I : Type*} [LinearOrder V] [Fintype V]
    [LinearOrder I] [Fintype I] (paths : I → Finset V) (A : Finset V) (B : Finset I) (d l : ℕ) :
    ∃ C⊆A, ∃ E⊆B,
      (∑ i : B, (rectanglePaths paths A B i).card)≤
        (∑ i : E, (rectanglePaths paths C E i).card)+d*A.card+l*B.card ∧
      (∀ v, d<(occurrences (rectanglePaths paths C E) v).card) ∧
      (∀ i, l<(rectanglePaths paths C E i).card) := by
  let total : ℝ := (A.card:ℝ)+(B.card:ℝ)
  let eps : ℝ := 1/(total+1)
  have denom : 0<total+1 := by dsimp [total]; positivity
  have epsPos : 0<eps := one_div_pos.mpr denom
  have fee : eps*(A.card:ℝ)+eps*(B.card:ℝ)<1 := by
    rw [← mul_add]
    change (1/(total+1))*total<1
    rw [one_div_mul_eq_div]
    exact (div_lt_one denom).2 (by linarith)
  obtain ⟨C,cSub,E,eSub,mass,minD,minL⟩ := rectanglePaths_prune paths A B
    (d := (d:ℝ)+eps) (l := (l:ℝ)+eps)
    (add_nonneg (Nat.cast_nonneg _) epsPos.le) (add_nonneg (Nat.cast_nonneg _) epsPos.le)
  refine ⟨C,cSub,E,eSub,?_,?_,?_⟩
  · by_contra! short
    have gap : ((∑ i : E, (rectanglePaths paths C E i).card : ℕ):ℝ)+d*A.card+l*B.card+1≤
        ((∑ i : B, (rectanglePaths paths A B i).card : ℕ):ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt short
    rw [add_mul,add_mul] at mass
    linarith only [mass,gap,fee]
  · intro v
    exact_mod_cast (show (d:ℝ)<(occurrences (rectanglePaths paths C E) v).card from by
      linarith only [minD v,epsPos])
  · intro i
    exact_mod_cast (show (l:ℝ)<(rectanglePaths paths C E i).card from by
      linarith only [minL i,epsPos])

private theorem rectanglePaths_mass_eq_intersection {V I : Type*} [LinearOrder V]
    [LinearOrder I] (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup)
    (A : Finset V) (B : Finset I) :
    (∑ i : B, (rectanglePaths (fun j => (pieces j).toFinset) A B i).card)=
      ∑ i ∈ B, ((pieces i).toFinset ∩ A).card := by
  rw [← B.sum_coe_sort (fun i => ((pieces i).toFinset ∩ A).card)]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (restrictListPaths pieces A B i).toFinset.card :=
      congrArg Finset.card (restrictListPaths_toFinset pieces A B i).symm
    _ = (restrictListPaths pieces A B i).length :=
      List.toFinset_card_of_nodup (restrictListPath_nodup (simple i.val) A)
    _ = _ := restrictListPath_length (simple i.val) A

/-- Pay the integer removal charges for the two actual rectangle
supports and obtain all four caps at the original averages. -/
theorem regularization_list_frozen_of_rounded_peel_rectangle {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M retention : ℕ}
    (pieces : I → List V) (simple : ∀ i, (pieces i).Nodup) (allowed : localOrderAdmissible half k pieces)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (length : ∀ i, (pieces i).length≤4*M/p)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card≤4*M/n)
    (upper : (∑ i, (pieces i).length)≤M)
    (A : Finset V) (B : Finset I) (fitV : A.card≤n) (fitI : B.card≤p)
    (enough : M+retention*(((M-1)/(4*n))*A.card+((M-1)/(4*p))*B.card)≤
      retention*(∑ i ∈ B, ((pieces i).toFinset ∩ A).card)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let marks := fun i => (pieces i).toFinset
  let d := (M-1)/(4*n)
  let l := (M-1)/(4*p)
  obtain ⟨C,cSub,E,eSub,peel,minD,minL⟩ := rectanglePaths_prune_integer marks A B d l
  let rows := restrictListPaths pieces C E
  have rowsSimple (i : E) : (rows i).Nodup := restrictListPath_nodup (simple i.val) C
  have rowsAllowed : localOrderAdmissible half k rows := by
    cases half
    · exact restrictListPaths_fullFree simple allowed C E
    · exact restrictListPaths_halfFree simple allowed C E
  have marksEq : (fun i => (rows i).toFinset) = rectanglePaths marks C E :=
    funext (restrictListPaths_toFinset pieces C E)
  have rowLength (i : E) : (rows i).length=(rectanglePaths marks C E i).card := by
    rw [← marksEq,List.toFinset_card_of_nodup (rowsSimple i)]
  have rowsMass : (∑ i, (rows i).length)=∑ i : E, (rectanglePaths marks C E i).card :=
    sum_congr rfl fun i _ => rowLength i
  have initialMass := rectanglePaths_mass_eq_intersection pieces simple A B
  have paid : retention*(∑ i ∈ B, ((pieces i).toFinset ∩ A).card)≤
      retention*(∑ i, (rows i).length)+retention*(d*A.card+l*B.card) := by
    rw [← initialMass,rowsMass,← Nat.mul_add]
    exact Nat.mul_le_mul_left retention (peel.trans_eq (Nat.add_assoc _ _ _))
  have retained : M≤retention*(∑ i, (rows i).length) :=
    Nat.le_of_add_le_add_right (enough.trans paid)
  have summed : (∑ i, (marks i).card)=(∑ i, (pieces i).length) :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  have rowsUpper : (∑ i, (rows i).length)≤M := by
    rw [rowsMass]
    exact (rectanglePaths_mass_le marks C E).trans (summed.trans_le upper)
  have originalLower {q x : ℕ} (positive : 0<q) (large : (M-1)/(4*q)<x) : (M:ℝ)/(4*(q:ℝ))≤x := by
    have mul : M-1<x*(4*q) := (Nat.div_lt_iff_lt_mul (by omega : 0<4*q)).mp large
    have exactBound : M≤x*(4*q) := by omega
    exact (div_le_iff₀ (by positivity : 0<4*(q:ℝ))).mpr (by exact_mod_cast exactBound)
  let clean := relabelListPathsFin rows
  obtain ⟨cleanSimple,cleanAllowed,cleanMass,cleanDegree,cleanLength⟩ :=
    relabelListPathsFin_spec rows rowsSimple rowsAllowed
  refine ⟨Fintype.card C,?_,Fintype.card E,?_,clean,cleanSimple,cleanAllowed,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_coe] using (card_le_card cSub).trans fitV
  · simpa only [Fintype.card_coe] using (card_le_card eSub).trans fitI
  · rwa [cleanMass]
  · rwa [cleanMass]
  · intro v
    rw [cleanDegree]
    let w : C := (Fintype.orderIsoFinOfCardEq C rfl) v
    change (M:ℝ)/(4*(n:ℝ))≤((occurrences (fun i => (rows i).toFinset) w).card:ℝ) ∧
      ((occurrences (fun i => (rows i).toFinset) w).card:ℝ)≤4*(M:ℝ)/n
    have same := congrArg (fun f : E → Finset C => (occurrences f w).card) marksEq
    rw [same]
    refine ⟨originalLower hn (minD w),?_⟩
    exact (Nat.cast_le.mpr ((rectanglePaths_degree_le marks C E w).trans (degree w.val))).trans
      (four_average_width hn dense).2.2
  · intro i
    rw [cleanLength]
    let j : E := (Fintype.orderIsoFinOfCardEq E rfl) i
    change (M:ℝ)/(4*(p:ℝ))≤(rows j).length ∧ ((rows j).length:ℝ)≤4*(M:ℝ)/p
    have cap := (restrictListPath_length (simple j.val) C).le.trans
      ((card_le_card inter_subset_left).trans (List.toFinset_card_le (pieces j.val)))
    exact ⟨(originalLower hp (minL j)).trans_eq (by exact_mod_cast (rowLength j).symm),
      (Nat.cast_le.mpr (cap.trans (length j.val))).trans (four_average_width hp long).2.2⟩

/-- Crop at the actual split widths and peel with the exact integer
lower-cap charge instead of the uniform half-mass allowance. -/
theorem regularization_list_frozen_after_quadratic_width_trim_of_rounded_peel {V I : Type*}
    [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I] {half : Bool} {k n p M retention : ℕ}
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k (listRegularizedPaths paths (4*M/n) (4*M/p)))
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (vertices : Fintype.card V≤n) (rows : Fintype.card I≤p) (upper : ∑ i, (paths i).length≤M)
    (enough : let K := ∑ i, (paths i).length
      M+retention*(quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M)≤retention*K) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let pieces := listRegularizedPaths paths D L
  have dPos : 0<D := (four_average_width hn dense).1
  have lPos : 0<L := (four_average_width hp long).1
  have pieceSimple := listRegularizedPaths_simple paths simple D L
  obtain ⟨mass,length,degree⟩ := regularization_list_mass_caps paths simple D L dPos lPos
  obtain ⟨A,fitV,B,fitI,trim⟩ :=
    listRegularizedPaths_exists_rectangle_of_quadratic_width_charge paths simple hn hp dense long vertices rows upper
  refine regularization_list_frozen_of_rounded_peel_rectangle pieces pieceSimple allowed hn hp dense long
    length degree (mass.trans_le upper) A B fitV fitI ?_
  let K := ∑ i, (paths i).length
  let base := frozenLowerPeelCharge n p M
  let cost := quadraticWidthTrimCharge n p M K
  let R := ∑ i ∈ B, ((pieces i).toFinset ∩ A).card
  have fee : ((M-1)/(4*n))*A.card+((M-1)/(4*p))*B.card≤base := by
    simpa only [base,frozenLowerPeelCharge,Nat.mul_comm n,Nat.mul_comm p] using
      (Nat.add_le_add (Nat.mul_le_mul_left ((M-1)/(4*n)) fitV) (Nat.mul_le_mul_left ((M-1)/(4*p)) fitI))
  have paid : M+retention*base≤retention*R := by
    apply Nat.le_of_add_le_add_right (b := retention*cost)
    have scaled := Nat.mul_le_mul_left retention (show K≤R+cost from trim)
    rw [Nat.mul_add] at scaled
    have combined : M+retention*(cost+base)≤retention*R+retention*cost := enough.trans scaled
    rw [Nat.mul_add] at combined
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left retention fee) M).trans paid

end OnlineReachabilityPreservers
