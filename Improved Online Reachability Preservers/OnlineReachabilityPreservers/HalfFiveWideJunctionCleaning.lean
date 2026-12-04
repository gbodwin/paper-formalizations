import OnlineReachabilityPreservers.HalfFiveHybridOppositeCleaning
import OnlineReachabilityPreservers.ShortReturnOverflow

/-! Remove shared incidences of overlong opposite components. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section OppositeJunctionRepair

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}

/-- A junction is an occurrence shared by two opposite cohorts of its row. -/
def OppositeJunction (rows : Fin p → List V) (i : Fin p) (x : V) : Prop :=
  ∃ j k, j ≠ k ∧ OppositeAtVertex rows x i j ∧ OppositeAtVertex rows x i k

/-- Count only junctions in a component exceeding the available row width. -/
noncomputable def wideOppositeJunctionCount (rows : Fin p → List V) (w : ℕ) : ℕ := by
  classical
  exact ∑ i, ((rows i).toFinset.filter
    (fun x => w < (shortReturnRowComponent rows 4 i x).card ∧ OppositeJunction rows i x)).card

/-- Keep the original row order while removing junctions of overlong
direct-opposite components. -/
noncomputable def discardWideOppositeJunctions (rows : Fin p → List V) (w : ℕ) (i : Fin p) : List V := by
  classical
  exact (rows i).filter fun x =>
    decide (¬ (w < (shortReturnRowComponent rows 4 i x).card ∧ OppositeJunction rows i x))

theorem discardWideOppositeJunctions_sublist (rows : Fin p → List V) (w : ℕ) (i : Fin p) :
    (discardWideOppositeJunctions rows w i).Sublist (rows i) := List.filter_sublist

/-- The count records exactly the erased incidences of a simple input. -/
theorem discardWideOppositeJunctions_mass (rows : Fin p → List V) (w : ℕ)
    (simple : ∀ i, (rows i).Nodup) :
    (∑ i, (discardWideOppositeJunctions rows w i).length) +
      wideOppositeJunctionCount rows w = ∑ i, (rows i).length := by
  classical
  unfold wideOppositeJunctionCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let erased := fun x => w < (shortReturnRowComponent rows 4 i x).card ∧ OppositeJunction rows i x
  have keptSimple := (discardWideOppositeJunctions_sublist rows w i).nodup (simple i)
  have keptEq : (discardWideOppositeJunctions rows w i).toFinset =
      (rows i).toFinset.filter (fun x => ¬ erased x) := by
    ext x
    simp only [List.mem_toFinset,discardWideOppositeJunctions,List.mem_filter,
      decide_eq_true_eq,mem_filter,erased]
  rw [← List.toFinset_card_of_nodup keptSimple, keptEq, ← List.toFinset_card_of_nodup (simple i)]
  exact (add_comm _ _).trans (card_filter_add_card_filter_not erased)

/-- After deleting the original wide junctions, every still-overlong
component can be paired with one opposite row. -/
theorem discardWideOppositeJunctions_single_partner (rows : Fin p → List V) (w : ℕ)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ partner, SinglePartnerLargeOppositeComponents (discardWideOppositeJunctions rows w) w partner := by
  classical
  let kept := discardWideOppositeJunctions rows w
  let sub := discardWideOppositeJunctions_sublist rows w
  have before {i a b} (step : Before kept i a b) : Before rows i a b :=
    listBefore_of_sublist (simple i) (sub i) step
  have original {i j x} (opposite : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
    obtain ⟨y, edges | edges⟩ := opposite
    · exact ⟨y,Or.inl ⟨before edges.1,before edges.2⟩⟩
    · exact ⟨y,Or.inr ⟨before edges.1,before edges.2⟩⟩
  apply singlePartnerLargeOppositeComponents_of_local_uniqueness kept
  intro i x wide j k ij ik
  have oldWide := wide.trans_le (card_le_card (shortReturnRowComponent_subset_of_sublist simple sub 4 i x))
  have survives : x ∈ kept i := ij.mem_both.1
  have good : ¬ (w < (shortReturnRowComponent rows 4 i x).card ∧ OppositeJunction rows i x) := by
    exact of_decide_eq_true (List.mem_filter.mp survives).2
  by_contra different
  exact good ⟨oldWide,j,k,different,original ij,original ik⟩

end OppositeJunctionRepair

/-- Instead of clipping an entire wide component, delete its junctions.
The quarter-mass budget includes only those incidences and the
recomputed high-degree branching count. -/
theorem regularization_list_frozen_half_five_of_wide_junction_count {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (few : let M := ∑ i, (rows i).length
      let w := 4*M/p
      wideOppositeJunctionCount rows w +
        highDegreeBranchingCount (discardWideOppositeJunctions rows w) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let w := 4*M/p
  let kept := discardWideOppositeJunctions rows w
  let sub := discardWideOppositeJunctions_sublist rows w
  have keptSimple (i) := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) (k := 5) simple sub free
  have accounting := discardWideOppositeJunctions_mass rows w simple
  change (∑ i, (kept i).length) + wideOppositeJunctionCount rows w = M at accounting
  obtain ⟨partner,pure⟩ := discardWideOppositeJunctions_single_partner rows w simple
  change wideOppositeJunctionCount rows w + highDegreeBranchingCount kept (4*M/n) ≤ M/4 at few
  apply regularization_list_frozen_half_five_of_single_partner_large_components
    (M := M) kept keptSimple keptFree hn hp dense long (by omega) partner pure
  omega

/-- The same junction test for literal distinct nonempty systems. -/
theorem regularization_literal_frozen_half_five_of_wide_junction_count {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (few : let M := ∑ i, (rows i).length
      let w := 4*M/p
      wideOppositeJunctionCount rows w +
        highDegreeBranchingCount (discardWideOppositeJunctions rows w) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 100*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 100) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_wide_junction_count
        rows (fun i => (valid i).2) free hn hp dense long few)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
