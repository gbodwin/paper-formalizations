import OnlineReachabilityPreservers.HalfFiveConcentratedRows
import OnlineReachabilityPreservers.HalfFiveDenseRectangle

/-! Half-five cleaning for incidence mass concentrated on a small support. -/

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

private theorem vertex_concentration_full_copy_charge {n M R full : ℕ}
    (hn : 0 < n) (degree : 2 ≤ 4*M/n) (fullMass : (4*M/n-1)*full ≤ R) :
    15*(((M-1)/(4*n))*full) ≤ R := by
  let d := (M-1)/(4*n)
  have byVertex : 4*(d*n) ≤ M := calc
    _ = d*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have dBound : 16*d ≤ 4*M/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    have paid := Nat.mul_le_mul_left 4 byVertex
    convert paid using 1; ring
  have dFull : 15*d ≤ 4*M/n-1 := by omega
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right full dFull).trans fullMass

private theorem vertex_concentration_peel_charge {n p q M R full short : ℕ}
    (hn : 0 < n) (degree : 2 ≤ 4*M/n)
    (shortFit : 2*short ≤ n) (fullMass : (4*M/n-1)*full ≤ R)
    (qFit : q ≤ p) (remaining : 41*M ≤ 100*R) :
    M + 200 * (((M-1)/(4*n))*(full+short) + ((M-1)/(4*p))*q) ≤ 200*R := by
  let d := (M-1)/(4*n)
  let l := (M-1)/(4*p)
  have completed := vertex_concentration_full_copy_charge hn degree fullMass
  have byVertex : 4*(d*n) ≤ M := calc
    _ = d*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have remainingSmall : 8*(d*short) ≤ M := calc
    _ = (4*d)*(2*short) := by ring
    _ ≤ (4*d)*n := Nat.mul_le_mul_left _ shortFit
    _ = 4*(d*n) := by ring
    _ ≤ _ := byVertex
  have byRow : 4*(l*q) ≤ M := calc
    _ ≤ 4*(l*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ qFit)
    _ = l*(4*p) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  change 15*(d*full) ≤ R at completed
  change 8*(d*short) ≤ M at remainingSmall
  change M + 200 * (d*(full+short)+l*q) ≤ 200*R
  simp only [Nat.mul_add]
  omega

private theorem rectangle_concentration_peel_charge {n p r q M K full short : ℕ}
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < M) (degree : 2 ≤ 4*M/n)
    (support : p*short+n*r ≤ n*p) (fullMass : (4*M/n-1)*full ≤ K)
    (rowCount : (2*M)*q ≤ (2*M)*r+p*K) (remaining : 5*M ≤ 16*K) :
    M + 400 * (((M-1)/(4*n))*(full+short) + ((M-1)/(4*p))*q) ≤ 400*K := by
  let d := (M-1)/(4*n)
  let l := (M-1)/(4*p)
  have completed := vertex_concentration_full_copy_charge hn degree fullMass
  have byVertex : 4*(d*n) ≤ M := calc
    _ = d*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have byRow : 4*(l*p) ≤ M := calc
    _ = l*(4*p) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have combined : 4*(d*short+l*r) ≤ M := by
    apply Nat.le_of_mul_le_mul_left (c := n*p) _ (Nat.mul_pos hn hp)
    calc
      _ = (4*(d*n))*(p*short)+(4*(l*p))*(n*r) := by ring
      _ ≤ M*(p*short)+M*(n*r) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ byVertex) (Nat.mul_le_mul_right _ byRow)
      _ = M*(p*short+n*r) := by ring
      _ ≤ M*(n*p) := Nat.mul_le_mul_left _ support
      _ = _ := by ring
  have path : 8*(l*q) ≤ 8*(l*r)+K := by
    apply Nat.le_of_mul_le_mul_left (c := M) _ positive
    calc
      _ = (4*l)*((2*M)*q) := by ring
      _ ≤ (4*l)*((2*M)*r+p*K) := Nat.mul_le_mul_left _ rowCount
      _ = M*(8*(l*r))+(4*(l*p))*K := by ring
      _ ≤ M*(8*(l*r))+M*K := Nat.add_le_add_left (Nat.mul_le_mul_right _ byRow) _
      _ = _ := by ring
  change 15*(d*full) ≤ K at completed
  change M + 400 * (d*(full+short)+l*q) ≤ 400*K
  simp only [Nat.mul_add]
  omega

private theorem regularization_list_frozen_half_five_of_packed_vertex_support
    {n p M retention : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : p ≤ M)
    (qFit : Fintype.card I ≤ p) (width : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M)
    (A : Finset (Fin n))
    (support : ∀ i v, v ∈ rows i → v ∈ A)
    (fits : ∀ complete remainder : ℕ, remainder ≤ A.card →
      (4*M/n-1)*complete ≤ (∑ i, (rows i).length) → complete+remainder ≤ n)
    (enough : ∀ complete remainder : ℕ, remainder ≤ A.card →
      (4*M/n-1)*complete ≤ (∑ i, (rows i).length) →
      M + retention * (((M-1)/(4*n))*(complete+remainder) + ((M-1)/(4*p))*Fintype.card I) ≤
        retention*(∑ i, (rows i).length)) :
    ∃ v ≤ n, ∃ s ≤ p, ∃ clean : Fin s → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let D := 4*M/n
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  let copies := oppositeCohortCopiedRows rows D
  let C := (univ : Finset (OppositeCohortCopy rows D)).filter fun v => v.fst ∈ A
  have project (i : I) : (copies i).map Sigma.fst = rows i :=
    oppositeCohortCopiedRows_project rows D i
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((project i).symm ▸ simple i)
  have copyLength (i : I) : (copies i).length = (rows i).length := by
    let projectVertex : OppositeCohortCopy rows D → Fin n := Sigma.fst
    have same : (copies i).map projectVertex = rows i := project i
    exact (List.length_map (f := projectVertex) (as := copies i)).symm.trans (congrArg List.length same)
  have copyMass : (∑ i, (copies i).length) = ∑ i, (rows i).length :=
    sum_congr rfl (fun i _ => copyLength i)
  have coverage (i : I) : (copies i).toFinset ⊆ C := by
    intro v on
    have member : v.fst ∈ (copies i).map Sigma.fst :=
      List.mem_map.mpr ⟨v, List.mem_toFinset.mp on, rfl⟩
    rw [project i] at member
    exact mem_filter.mpr ⟨mem_univ _, support i v.fst member⟩
  obtain ⟨complete, remainder, count, remainderBound, completeMass⟩ :=
    oppositeCohortCopiedRows_supported_profile rows simple unique D Dwide A
  change C.card = complete+remainder at count
  have fit : C.card ≤ n := by rw [count]; exact fits complete remainder remainderBound completeMass
  have charge := enough complete remainder remainderBound completeMass
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  have copyDegree := (oppositeCohortCopiedRows_profile D Dwide unique).1
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
    copies copySimple copyFree hn hp (by omega) long (fun i => (copyLength i).trans_le (width i))
    copyDegree (copyMass.trans_le upper) C univ fit (by simpa using qFit) ?_
  simp only [card_univ]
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
  refine regularization_list_frozen_half_five_of_packed_vertex_support (retention := 200)
    fitted fittedSimple fittedFree fittedUnique hn hp highN long
    (by simpa only [Fintype.card_fin] using qFit) width remainUpper A fittedSupport ?_ ?_
  · intro complete remainder remainderBound completeMass
    have capacity := packed_degree_trim_capacity hn highN
    have longFit : 2*complete ≤ n := by
      apply Nat.le_of_mul_le_mul_left (c := 4*M/n-1) _ (by
        have := (Nat.le_div_iff_mul_le hn).mpr (show 2*n ≤ 4*M by omega)
        omega)
      calc
        _ = 2*((4*M/n-1)*complete) := by ring
        _ ≤ 2*(∑ i, (fitted i).length) := Nat.mul_le_mul_left _ completeMass
        _ ≤ 2*M := Nat.mul_le_mul_left _ remainUpper
        _ ≤ _ := by omega
    omega
  intro complete remainder remainderBound completeMass
  have shortFit : 2*remainder ≤ n := (Nat.mul_le_mul_left _ remainderBound).trans few
  simpa only [Fintype.card_fin] using
    (vertex_concentration_peel_charge hn (by apply (Nat.le_div_iff_mul_le hn).mpr; omega)
      shortFit completeMass qFit remainLower)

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

/-- Rectangle concentration with uneven support sizes. Each selected
axis uses at most three quarters of its budget, and the two selected
fractions sum to at most one. -/
theorem regularization_list_frozen_half_five_of_asymmetric_concentrated_rectangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (fewV : 4*A.card ≤ 3*n) (fewI : 4*B.card ≤ 3*p)
    (supportBudget : p*A.card+n*B.card ≤ n*p)
    (concentrated : 3*(∑ i, (rows i).length) ≤ 5*listRectangleMass rows A B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 400*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v, vFit, q, qFit, clean, valid, allowed, retain, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, valid, fun _ ok bridge _ => (allowed ok).false bridge, by omega, upper, caps⟩
  let r := B.card
  let order : Fin r ≃o B := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
  let base (i : Fin r) := rows (order i).val
  let selected (i : Fin r) := (base i).filter fun v => decide (v ∈ A)
  have baseFree : HalfBridgeFree (Before base) 5 := by
    intro k bound bridge earlier
    exact free bound (bridge.mapPaths (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective) (fun _ _ _ step => step)) (order.strictMono earlier)
  have selectedSub (i : Fin r) : (selected i).Sublist (base i) := List.filter_sublist
  have selectedSimple (i : Fin r) : (selected i).Nodup := (selectedSub i).nodup (simple (order i).val)
  have selectedFree :=
    localOrderAdmissible_of_sublist (half := true) (fun i => simple (order i).val) selectedSub baseFree
  have onSupport {i : Fin r} {v : Fin n} (on : v ∈ selected i) : v ∈ A :=
    of_decide_eq_true (List.mem_filter.mp on).2
  have massSelected : (∑ i, (selected i).length) = listRectangleMass rows A B := by
    calc
      _ = ∑ i, ((rows (order i).val).toFinset ∩ A).card := by
        apply sum_congr rfl
        intro i _
        have exactSet : (selected i).toFinset = (rows (order i).val).toFinset ∩ A := by
          ext v
          simp [selected, base, List.mem_toFinset]
        rw [← List.toFinset_card_of_nodup (selectedSimple i), exactSet]
      _ = ∑ i : B, ((rows i.val).toFinset ∩ A).card :=
        Equiv.sum_comp order.toEquiv (fun i : B => ((rows i.val).toFinset ∩ A).card)
      _ = _ := sum_attach B (fun i => ((rows i).toFinset ∩ A).card)
  have selectedUpper : (∑ i, (selected i).length) ≤ M := by
    rw [massSelected]
    unfold listRectangleMass
    exact (sum_le_sum fun i _ => (card_le_card inter_subset_left).trans_eq
      (List.toFinset_card_of_nodup (simple i))).trans (sum_le_sum_of_subset (subset_univ B))
  have freeThree : HalfBridgeFree (Before selected) 3 := fun _ h => selectedFree (h.trans (by decide))
  obtain ⟨repair, subRepair, uniqueRepair, retain⟩ :=
    exists_twelve_twenty_thirds_partner_repair selected selectedSimple freeThree
  have repairSimple (i : Fin r) : (repair i).Nodup :=
    (subRepair i).nodup (selectedSimple i)
  let K := (5*M+15)/16
  have positive : 0 < M := hn.trans_le dense
  have repairLower : 5*M ≤ 16*(∑ i, (repair i).length) := by
    rw [massSelected] at retain
    omega
  have KFit : K ≤ ∑ i, (repair i).length := by dsimp [K]; omega
  obtain ⟨kept, smaller, unique, exactK⟩ :=
    exists_partner_unique_sublist_of_exact_mass repair repairSimple uniqueRepair KFit
  have sub (i : Fin r) : (kept i).Sublist (selected i) := (smaller i).trans (subRepair i)
  have keptSimple (i : Fin r) : (kept i).Nodup := (sub i).nodup (selectedSimple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) selectedSimple sub selectedFree
  have halfMass : 2*K ≤ M := by dsimp [K]; omega
  have keptUpper : K ≤ M := by omega
  have keptLower : 5*M ≤ 16*K := by dsimp [K]; omega
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, count⟩ :=
    exists_aligned_path_pieces_with_row_count_bound kept keptSimple keptFree unique hp long
  let J := Σₗ i : Fin r, Fin (sizes i)
  rw [exactK] at mass count
  change 2*M*Fintype.card J ≤ 2*M*r+p*K at count
  have fit : Fintype.card J ≤ p := by
    apply Nat.le_of_mul_le_mul_left (c := 2*M) _ (by positivity)
    calc
      _ ≤ 2*M*r+p*K := count
      _ ≤ (2*M)*p := by
        have byRows := Nat.mul_le_mul_right M (show 4*r ≤ 3*p from fewI)
        have byMass := Nat.mul_le_mul_left p halfMass
        nlinarith only [byRows, byMass]
  have pieceSupport (i : J) (v : Fin n) (on : v ∈ pieces i) : v ∈ A := by
    have live : 0 < (occurrences (fun j => (pieces j).toFinset) v).card :=
      card_pos.mpr ⟨i, mem_occurrences.mpr (List.mem_toFinset.mpr on)⟩
    rw [degrees] at live
    obtain ⟨j, hit⟩ := card_pos.mp live
    have onKept : v ∈ kept j :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit)
    exact onSupport ((sub j).subset onKept)
  have highN : 8*n ≤ M := by have := Nat.mul_le_mul_left 8 (le_max_left n p); omega
  have Dwide : 2 ≤ 4*M/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  refine regularization_list_frozen_half_five_of_packed_vertex_support (retention := 400)
    pieces pieceSimple pieceFree pieceUnique hn hp highN long fit width
    (mass.trans_le keptUpper) A pieceSupport ?_ ?_
  · intro complete remainder remainderBound completeMass
    have capacity := packed_degree_trim_capacity hn highN
    have longFit : 4*complete ≤ n := by
      apply Nat.le_of_mul_le_mul_left (c := 4*M/n-1) _ (by omega)
      calc
        _ = 4*((4*M/n-1)*complete) := by ring
        _ ≤ 4*(∑ i, (pieces i).length) := Nat.mul_le_mul_left _ completeMass
        _ = 4*K := by rw [mass]
        _ ≤ _ := by omega
    omega
  intro complete remainder remainderBound completeMass
  rw [mass] at completeMass ⊢
  have support : p*remainder+n*r ≤ n*p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left p remainderBound) _).trans supportBudget
  exact rectangle_concentration_peel_charge hn hp positive Dwide support completeMass count keptLower

/-- Uneven rectangle supports for distinct nonempty input and output. -/
theorem regularization_literal_frozen_half_five_of_asymmetric_concentrated_rectangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (fewV : 4*A.card ≤ 3*n) (fewI : 4*B.card ≤ 3*p)
    (supportBudget : p*A.card+n*B.card ≤ n*p)
    (concentrated : 3*(∑ i, (rows i).length) ≤ 5*listRectangleMass rows A B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 400*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 400) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_asymmetric_concentrated_rectangle rows
        (fun i => (valid i).2) free hn hp dense long A B fewV fewI supportBudget concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- A rectangle carrying three fifths of the original mass and using at
most half the vertices and paths yields all four half-five starting caps.
Every piece of the retained repair and every degree copy fit the budgets. -/
theorem regularization_list_frozen_half_five_of_concentrated_rectangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (fewV : 2*A.card ≤ n) (fewI : 2*B.card ≤ p)
    (concentrated : 3*(∑ i, (rows i).length) ≤ 5*listRectangleMass rows A B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 400*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_asymmetric_concentrated_rectangle rows simple free
    hn hp dense long A B (by omega) (by omega) _ concentrated
  have scaled := Nat.add_le_add (Nat.mul_le_mul_left p fewV) (Nat.mul_le_mul_left n fewI)
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  convert scaled using 1 <;> ring

/-- Rectangle concentration for distinct nonempty input and output. -/
theorem regularization_literal_frozen_half_five_of_concentrated_rectangle {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (fewV : 2*A.card ≤ n) (fewI : 2*B.card ≤ p)
    (concentrated : 3*(∑ i, (rows i).length) ≤ 5*listRectangleMass rows A B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 400*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 400) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_concentrated_rectangle rows
        (fun i => (valid i).2) free hn hp dense long A B fewV fewI concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
