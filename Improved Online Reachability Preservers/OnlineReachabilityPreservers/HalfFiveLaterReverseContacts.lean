import OnlineReachabilityPreservers.HalfFiveDynamicOppositeRepair
import OnlineReachabilityPreservers.HalfFivePackedVertexCohorts

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section Contacts

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}

/-- Every label after the first common label in the earlier row charges
exactly one later reverse contact for that pair. -/
theorem laterReversePartner_card_eq_common_sub_one {rows : Fin p → List V}
    (free : HalfBridgeFree (Before rows) 2) {i j : Fin p}
    (arrives : i < j) (occupied : ((rows i).toFinset ∩ (rows j).toFinset).Nonempty) :
    (by classical exact ({x ∈ univ | LaterReversePartner rows x i j} : Finset V).card) =
      ((rows i).toFinset ∩ (rows j).toFinset).card - 1 := by
  classical
  let common := (rows i).toFinset ∩ (rows j).toFinset
  obtain ⟨first,onFirst,least⟩ := exists_min_image common (rows i).idxOf occupied
  have ⟨firstI,firstJ⟩ := mem_inter.mp onFirst
  have exactSet : ({x ∈ univ | LaterReversePartner rows x i j} : Finset V) = common.erase first := by
    ext x
    constructor
    · intro inSet
      obtain ⟨_,y,yx,xy⟩ := (mem_filter.mp inSet).2
      have yCommon : y ∈ common := mem_inter.mpr ⟨List.mem_toFinset.mpr yx.1,List.mem_toFinset.mpr xy.2.1⟩
      have distinct : x ≠ first := by
        rintro rfl
        exact (least y yCommon).not_gt yx.2.2
      exact mem_erase.mpr ⟨distinct,
        mem_inter.mpr ⟨List.mem_toFinset.mpr yx.2.1,List.mem_toFinset.mpr xy.1⟩⟩
    · intro on
      obtain ⟨different,onCommon⟩ := mem_erase.mp on
      obtain ⟨xi,xj⟩ := mem_inter.mp onCommon
      have firstThen : Before rows i first x := by
        rcases listBefore_total (List.mem_toFinset.mp firstI) (List.mem_toFinset.mp xi) different.symm with step | step
        · exact step
        · exact ((least x onCommon).not_gt step.2.2).elim
      have thenFirst : Before rows j x first := by
        rcases listBefore_total (List.mem_toFinset.mp xj) (List.mem_toFinset.mp firstJ) different with step | step
        · exact step
        · exact (no_parallel_list_steps free le_rfl arrives.ne firstThen step).elim
      exact mem_filter.mpr ⟨mem_univ _,arrives,first,firstThen,thenFirst⟩
  rw [exactSet,card_erase_of_mem onFirst]

/-- The occupied cells with a later reverse partner. -/
noncomputable def laterReverseContactCells (rows : Fin p → List V) : Finset (Fin p × V) := by
  classical
  exact (pieceIncidences rows univ).filter (fun cell => ∃ j, LaterReversePartner rows cell.2 cell.1 j)

theorem oppositePairOverlapPotential_eq_contact_card {rows : Fin p → List V}
    (free : HalfBridgeFree (Before rows) 3) :
    oppositePairOverlapPotential rows = (laterReverseContactCells rows).card := by
  classical
  let pairs := orderedOppositePairs rows
  let charges (a : Fin p × Fin p) := (univ : Finset V).filter (fun x => LaterReversePartner rows x a.1 a.2)
  have exactSum : oppositePairOverlapPotential rows = (pairs.sigma charges).card := by
    rw [card_sigma,oppositePairOverlapPotential]
    change (∑ a ∈ pairs, (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1)) =
      ∑ a ∈ pairs, (charges a).card
    apply sum_congr rfl
    intro a on
    obtain ⟨x,early,pair⟩ := mem_orderedOppositePairs.mp on
    have xOn : x ∈ (rows a.1).toFinset ∩ (rows a.2).toFinset :=
      mem_inter.mpr ⟨List.mem_toFinset.mpr pair.mem_both.1,List.mem_toFinset.mpr pair.mem_both.2⟩
    exact (laterReversePartner_card_eq_common_sub_one (fun _ h => free (h.trans (by decide))) early ⟨x,xOn⟩).symm
  rw [exactSum]
  apply card_bij (fun cell _ => (cell.1.1,cell.2))
  · intro cell on
    have directed := (mem_filter.mp (mem_sigma.mp on).2).2
    obtain ⟨early,y,left,right⟩ := directed
    exact mem_filter.mpr
      ⟨mem_pieceIncidences.mpr ⟨mem_univ _,left.2.1⟩,cell.1.2,early,y,left,right⟩
  · rintro ⟨⟨i,j⟩,x⟩ one ⟨⟨i',j'⟩,x'⟩ two same
    have iEq : i = i' := congrArg Prod.fst same
    have xEq : x = x' := congrArg Prod.snd same
    subst i'
    subst x'
    have jEq := laterReversePartner_unique free (by decide)
      (mem_filter.mp (mem_sigma.mp one).2).2 (mem_filter.mp (mem_sigma.mp two).2).2
    change j = j' at jEq
    subst j'
    rfl
  · rintro ⟨i,x⟩ on
    obtain ⟨j,directed⟩ := (mem_filter.mp on).2
    obtain ⟨early,y,forward,backward⟩ : LaterReversePartner rows x i j := directed
    have opposite : OppositeAtVertex rows x i j := ⟨y,Or.inr ⟨backward,forward⟩⟩
    exact ⟨⟨(i,j),x⟩,mem_sigma.mpr ⟨mem_orderedOppositePairs.mpr ⟨x,early,opposite⟩,
      mem_filter.mpr ⟨mem_univ _,early,y,forward,backward⟩⟩,rfl⟩

/-- A row's first incidence and a label's latest incidence cannot pay any
later reverse contact. A cell satisfying both conditions is counted once. -/
noncomputable def firstOrLatestCells (rows : Fin p → List V) : Finset (Fin p × V) := by
  classical
  exact (pieceIncidences rows univ).filter (fun cell =>
    (rows cell.1).head? = some cell.2 ∨ ∀ j, cell.1 < j → cell.2 ∉ rows j)

theorem oppositePairOverlapPotential_add_first_or_latest_le_mass {rows : Fin p → List V}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    oppositePairOverlapPotential rows + (firstOrLatestCells rows).card ≤ ∑ i, (rows i).length := by
  classical
  have within : laterReverseContactCells rows ∪ firstOrLatestCells rows ⊆ pieceIncidences rows univ :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have separate : Disjoint (laterReverseContactCells rows) (firstOrLatestCells rows) := by
    apply disjoint_left.mpr
    rintro ⟨i,x⟩ contact boundary
    obtain ⟨j,early,y,forward,backward⟩ := (mem_filter.mp contact).2
    rcases (mem_filter.mp boundary).2 with first | last
    · cases shape : rows i with
      | nil => simp [shape] at first
      | cons h rest =>
        have same : x = h := by simpa [shape] using first.symm
        have order := forward.2.2
        rw [shape,same,List.idxOf_cons_self] at order
        omega
    · exact last j early backward.1
  rw [oppositePairOverlapPotential_eq_contact_card free,← card_union_of_disjoint separate,
    ← pieceIncidences_card simple univ]
  exact card_le_card within

end Contacts

/-- A partner repair from the exact overlap charge suffices when it can
keep nine sixteenths of the original mass. -/
theorem regularization_list_frozen_half_five_of_later_reverse_contact_count {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (budget : 8 * (laterReverseContactCells rows).card ≤ 7 * (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  rw [← oppositePairOverlapPotential_eq_contact_card freeThree] at budget
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_of_initial_potential rows simple
  exact ⟨kept, sub, unique, by omega⟩

/-- First or latest incidences pay for original-average fitting when their
union covers at least one eighth of the input incidences. -/
theorem regularization_list_frozen_half_five_of_first_or_latest_credit {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (credit : (∑ i, (rows i).length) ≤ 8 * (firstOrLatestCells rows).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_later_reverse_contact_count rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  have paid := oppositePairOverlapPotential_add_first_or_latest_le_mass simple freeThree
  rw [oppositePairOverlapPotential_eq_contact_card freeThree] at paid
  omega

/-- The first or latest incidence criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_first_or_latest_credit {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (credit : (∑ i, (rows i).length) ≤ 8 * (firstOrLatestCells rows).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_first_or_latest_credit rows
        (fun i => (valid i).2) free hn hp dense long credit)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
