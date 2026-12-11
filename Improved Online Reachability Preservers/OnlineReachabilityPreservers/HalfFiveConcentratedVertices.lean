import OnlineReachabilityPreservers.HalfFiveSequentialFitting

/-! Keep the original half-five caps when most mass uses few vertices. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- On a prescribed support, at most one degree copy per original
vertex is short. The remaining copies have at least `width-1` incidences. -/
theorem oppositeCohortCopiedRows_supported_profile {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    (unique : UniqueOppositePartnersAtVertices rows) (width : ℕ) (wide : 2 ≤ width)
    (A : Finset V) :
    let C := (univ : Finset (OppositeCohortCopy rows width)).filter fun v => v.fst ∈ A
    ∃ complete remainder : ℕ, C.card = complete + remainder ∧ remainder ≤ A.card ∧
      (width-1)*complete ≤ ∑ i, (rows i).length := by
  classical
  let C := (univ : Finset (OppositeCohortCopy rows width)).filter fun v => v.fst ∈ A
  let full := C.filter fun v => v.snd.val ≠ 0
  let short := C.filter fun v => v.snd.val = 0
  have split : C.card = full.card + short.card := by
    simpa only [full,short,not_not] using (card_filter_add_card_filter_not (s := C)
      (fun v => v.snd.val ≠ 0)).symm
  have few : short.card ≤ A.card := by
    apply card_le_card_of_injOn Sigma.fst
    · intro v hit
      exact (mem_filter.mp (mem_filter.mp hit).1).2
    · rintro ⟨v,i⟩ left ⟨w,j⟩ right same
      change v = w at same
      subst w
      exact congrArg (Sigma.mk v) (Fin.ext ((mem_filter.mp left).2.trans (mem_filter.mp right).2.symm))
  let copies := oppositeCohortCopiedRows rows width
  let degree := fun v => (occurrences (fun i => (copies i).toFinset) v).card
  have filled (v : OppositeCohortCopy rows width) (on : v ∈ full) : width-1 ≤ degree v := by
    have profile := packedComponentBin_profile (oppositeCohortGraph rows v.fst) wide
      (oppositeCohortGraph_components_card_le_two unique v.fst) v.snd
    change width-1 ≤ (occurrences (fun i => (oppositeCohortCopiedRows rows width i).toFinset) v).card
    rw [oppositeCohortCopiedRows_degree_eq_bin_length]
    exact (by omega : width-1 ≤ width-2+1).trans (profile.2 (mem_filter.mp on).2)
  have counts : (∑ v, degree v) = ∑ i, (rows i).length := by
    rw [show (∑ v, degree v) = ∑ i, (copies i).toFinset.card from sum_occurrences _]
    refine sum_congr rfl (fun i _ => ?_)
    have project := oppositeCohortCopiedRows_project rows width i
    have nodup : (copies i).Nodup := List.Nodup.of_map Sigma.fst (project.symm ▸ simple i)
    rw [List.toFinset_card_of_nodup nodup, ← project, List.length_map]
  refine ⟨full.card, short.card, split, few, ?_⟩
  calc
    _ = ∑ _ ∈ full, (width-1) := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ full, degree v := sum_le_sum filled
    _ ≤ ∑ v, degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := counts

private theorem fitted_vertex_concentration_mass {M K R loss : ℕ}
    (positive : 0 < M) (lower : 10*M ≤ 23*K) (upper : K ≤ M)
    (split : R+loss = K) (paid : 8*M*loss ≤ K^2) : 41*M ≤ 100*R := by
  have mPos : 0 < (M:ℝ) := Nat.cast_pos.mpr positive
  have low : 10*(M:ℝ) ≤ 23*(K:ℝ) := by exact_mod_cast lower
  have high : (K:ℝ) ≤ (M:ℝ) := by exact_mod_cast upper
  have balance : (R:ℝ)+(loss:ℝ) = K := by exact_mod_cast split
  have lossBound : 8*(M:ℝ)*(loss:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast paid
  have monotone := mul_nonneg (sub_nonneg.mpr low)
    (show 0 ≤ 174*(M:ℝ)-23*(K:ℝ) by linarith)
  have reserve : 41*(M:ℝ)*M ≤ 100*(R:ℝ)*M := by
    nlinarith only [monotone, lossBound,
      congrArg (fun x : ℝ => (M:ℝ)*x) balance, sq_nonneg (M:ℝ)]
  exact_mod_cast (le_of_mul_le_mul_right reserve mPos)

private theorem vertex_concentration_peel_charge {n p q M R full short : ℕ}
    (hn : 0 < n) (degree : 2 ≤ 4*M/n)
    (shortFit : 2*short ≤ n) (fullMass : (4*M/n-1)*full ≤ R)
    (qFit : q ≤ p) (remaining : 41*M ≤ 100*R) :
    M + 200 * (((M-1)/(4*n))*(full+short) + ((M-1)/(4*p))*q) ≤ 200*R := by
  let d := (M-1)/(4*n)
  let l := (M-1)/(4*p)
  have byVertex : 4*(d*n) ≤ M := calc
    _ = d*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have byRow : 4*(l*q) ≤ M := calc
    _ ≤ 4*(l*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ qFit)
    _ = l*(4*p) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have dBound : 16*d ≤ 4*M/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    have paid := Nat.mul_le_mul_left 4 byVertex
    convert paid using 1; ring
  have dFull : 15*d ≤ 4*M/n-1 := by omega
  have completed : 15*(d*full) ≤ R := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right full dFull).trans fullMass
  have remainingSmall : 8*(d*short) ≤ M := calc
    _ = (4*d)*(2*short) := by ring
    _ ≤ (4*d)*n := Nat.mul_le_mul_left _ shortFit
    _ = 4*(d*n) := by ring
    _ ≤ _ := byVertex
  change M + 200 * (d*(full+short)+l*q) ≤ 200*R
  simp only [Nat.mul_add]
  omega

private theorem regularization_list_frozen_half_five_of_packed_vertex_support
    {n p q M : ℕ} (rows : Fin q → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : p ≤ M)
    (qFit : q ≤ p) (width : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (lower : 41*M ≤ 100*(∑ i, (rows i).length))
    (A : Finset (Fin n)) (few : 2*A.card ≤ n)
    (support : ∀ i v, v ∈ rows i → v ∈ A) :
    ∃ v ≤ n, ∃ s ≤ p, ∃ clean : Fin s → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 200*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let D := 4*M/n
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  let copies := oppositeCohortCopiedRows rows D
  let C := (univ : Finset (OppositeCohortCopy rows D)).filter fun v => v.fst ∈ A
  have project (i : Fin q) : (copies i).map Sigma.fst = rows i :=
    oppositeCohortCopiedRows_project rows D i
  have copySimple (i : Fin q) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((project i).symm ▸ simple i)
  have copyLength (i : Fin q) : (copies i).length = (rows i).length := by
    let projectVertex : OppositeCohortCopy rows D → Fin n := Sigma.fst
    have same : (copies i).map projectVertex = rows i := project i
    exact (List.length_map (f := projectVertex) (as := copies i)).symm.trans (congrArg List.length same)
  have copyMass : (∑ i, (copies i).length) = ∑ i, (rows i).length :=
    sum_congr rfl (fun i _ => copyLength i)
  have coverage (i : Fin q) : (copies i).toFinset ⊆ C := by
    intro v on
    have member : v.fst ∈ (copies i).map Sigma.fst :=
      List.mem_map.mpr ⟨v, List.mem_toFinset.mp on, rfl⟩
    rw [project i] at member
    exact mem_filter.mpr ⟨mem_univ _, support i v.fst member⟩
  obtain ⟨complete, remainder, count, remainderBound, completeMass⟩ :=
    oppositeCohortCopiedRows_supported_profile rows simple unique D Dwide A
  change C.card = complete+remainder at count
  have shortFit : 2*remainder ≤ n := (Nat.mul_le_mul_left _ remainderBound).trans few
  have capacity := packed_degree_trim_capacity hn dense
  change 16*M ≤ 4*((D-1)*n)+8*n at capacity
  have longFit : 2*complete ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := D-1) _ (by omega)
    calc
      _ = 2*((D-1)*complete) := by ring
      _ ≤ 2*(∑ i, (rows i).length) := Nat.mul_le_mul_left _ completeMass
      _ ≤ 2*M := Nat.mul_le_mul_left _ upper
      _ ≤ _ := by omega
  have fit : C.card ≤ n := by omega
  have charge := vertex_concentration_peel_charge (q := q) hn Dwide shortFit completeMass qFit lower
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  have copyDegree := (oppositeCohortCopiedRows_profile D Dwide unique).1
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
    copies copySimple copyFree hn hp (by omega) long (fun i => (copyLength i).trans_le (width i))
    copyDegree (copyMass.trans_le upper) C univ fit (by simpa using qFit) ?_
  simp only [card_univ,Fintype.card_fin]
  rw [count]
  apply charge.trans_eq
  congr 1
  exact sum_congr rfl fun i _ => by
    have same : (copies i).toFinset ∩ C = (copies i).toFinset :=
      Finset.inter_eq_left.mpr (coverage i)
    exact (copyLength i).symm.trans
      ((List.toFinset_card_of_nodup (copySimple i)).symm.trans (congrArg Finset.card same).symm)

/-- For simple half-five-free rows, if at least five sixths of the mass
uses at most half the original vertices, one avoids degree trimming. The
witness keeps all four original-average caps and at least a two hundredth
of the original mass, with no bound on opposite-overlap sizes. -/
theorem regularization_list_frozen_half_five_of_concentrated_vertices {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (few : 2*A.card ≤ n)
    (concentrated : 5*(∑ i, (rows i).length) ≤
      6*(∑ i, ((rows i).toFinset ∩ A).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 200*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v, vFit, q, qFit, clean, valid, allowed, retain, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, valid, fun _ ok bridge _ => (allowed ok).false bridge, by omega, upper, caps⟩
  let selected (i : Fin p) := (rows i).filter fun v => decide (v ∈ A)
  have selectedSub (i : Fin p) : (selected i).Sublist (rows i) := List.filter_sublist
  have selectedSimple (i : Fin p) : (selected i).Nodup := (selectedSub i).nodup (simple i)
  have onSupport {i : Fin p} {v : Fin n} (on : v ∈ selected i) : v ∈ A :=
    of_decide_eq_true (List.mem_filter.mp on).2
  have selectedFree := localOrderAdmissible_of_sublist (half := true) simple selectedSub free
  have massSelected : ∑ i, (selected i).length = ∑ i, ((rows i).toFinset ∩ A).card := by
    apply sum_congr rfl
    intro i _
    have exactSet : (selected i).toFinset = (rows i).toFinset ∩ A := by
      ext v
      simp [selected, List.mem_toFinset]
    rw [← List.toFinset_card_of_nodup (selectedSimple i), exactSet]
  have freeThree : HalfBridgeFree (Before selected) 3 := fun _ h => selectedFree (h.trans (by decide))
  obtain ⟨kept, sub, unique, retain⟩ :=
    exists_twelve_twenty_thirds_partner_repair selected selectedSimple freeThree
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (selectedSimple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) selectedSimple sub selectedFree
  let K := ∑ i, (kept i).length
  have keptUpper : K ≤ M := sum_le_sum fun i _ => ((sub i).trans (selectedSub i)).length_le
  have keptLower : 10*M ≤ 23*K := by
    rw [massSelected] at retain
    omega
  have highN : 8*n ≤ M := by have := Nat.mul_le_mul_left 8 (le_max_left n p); omega
  obtain ⟨q, qFit, fitted, loss, fittedSimple, fittedFree, fittedUnique, width, mass, payment, degrees⟩ :=
    exists_aligned_path_pieces_with_fitted_budget_and_degrees kept keptSimple keptFree unique hp long keptUpper
  have remainUpper : (∑ i, (fitted i).length) ≤ M := by omega
  have remainLower : 41*M ≤ 100*(∑ i, (fitted i).length) :=
    fitted_vertex_concentration_mass (hn.trans_le dense) keptLower keptUpper mass payment
  have fittedSupport (i : Fin q) (v : Fin n) (on : v ∈ fitted i) : v ∈ A := by
    have live : 0 < (occurrences (fun j => (fitted j).toFinset) v).card :=
      card_pos.mpr ⟨i, mem_occurrences.mpr (List.mem_toFinset.mpr on)⟩
    obtain ⟨j, hit⟩ := card_pos.mp (live.trans_le (degrees v))
    have onKept : v ∈ kept j :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit)
    exact onSupport ((sub j).subset onKept)
  exact regularization_list_frozen_half_five_of_packed_vertex_support fitted fittedSimple
    fittedFree fittedUnique hn hp highN long qFit width remainUpper remainLower A few fittedSupport

/-- Vertex concentration with distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_concentrated_vertices {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (few : 2*A.card ≤ n)
    (concentrated : 5*(∑ i, (rows i).length) ≤
      6*(∑ i, ((rows i).toFinset ∩ A).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 200*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 200) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_concentrated_vertices rows
        (fun i => (valid i).2) free hn hp dense long A few concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
