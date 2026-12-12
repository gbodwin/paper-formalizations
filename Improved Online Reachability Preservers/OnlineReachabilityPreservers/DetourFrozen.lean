import OnlineReachabilityPreservers.DetourWalk
import OnlineReachabilityPreservers.FullSevenForcedFrozen
import OnlineReachabilityPreservers.WidthBlockProfiles

/-! Original-average bounds from a large subfamily without short cycles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M : ℕ}

/-- Here the reference mass need not be the mass of the retained rows. -/
theorem frozen_of_safe_blocks {half : Bool} (core : Fin p → List (Fin n)) (ss : ∀ i, (core i).Nodup)
    (legal : localOrderAdmissible half h (listRegularizedPaths core (4*M/n) (4*M/p)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (core i).length) ≤ M) (share : 4*M ≤ 7*∑ i, (core i).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half h clean ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices core D
  have nd (i) : (copies i).Nodup := splitListVertices_simple core D i (ss i)
  have hd : 0 < D := (four_average_width hn dense).1
  have hl : 0 < L := (four_average_width hp long).1
  have width := (regularization_list_mass_caps core ss D L hd hl).2.1
  refine regularization_list_frozen_after_packing_standard_degree_copies_of_mass
    (half := half) (k := h) core hn hp dense long upper (packed_score_294_of_four_sevenths upper share) ?_
  let sizes (i) := blockCount (copies i).toFinset L
  refine ⟨sizes,splitListPaths copies L,listRegularizedPaths_simple core ss D L,legal,width,
    splitListPaths_size copies nd L,splitListPaths_degree_eq copies nd L,?_⟩
  obtain ⟨full,fill,rest⟩ := splitListPaths_full_block_profile copies nd hl
  rw [Fintype.card_fin] at rest
  refine (card_le_card ?_).trans rest.le
  intro j hj
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  have low : (splitListPaths copies L j).length ≤ L/2 := (mem_filter.mp hj).2
  rw [fill j h] at low
  omega

theorem frozen_of_no_walk (core : Fin p → List (Fin n)) (ss : ∀ i, (core i).Nodup)
    (safe : NoShortOtherRowWalk core h)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (core i).length) ≤ M) (share : 4*M ≤ 7*∑ i, (core i).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) h ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  exact frozen_of_safe_blocks (half := false) (h := h) core ss
    (listRegularizedPaths_fullFree_of_no_short_otherRowWalk core ss safe _ _)
    hn hp dense long upper share

theorem frozen (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length) (safe : NoCycle core h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have legal : BridgeFree (Before core) (h+5) :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (half := false) (k := h+5)
      ss sub free
  exact frozen_of_no_walk core (fun i => (sub i).nodup (ss i)) (safe.noWalk pos legal)
    hn hp dense long (sum_le_sum fun i _ => (sub i).length_le) share

theorem frozen_literal (rows core : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length) (safe : NoCycle core h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5)
    rows distinct ne ss free (by omega) hn hp dense (by decide)
    (fun long => frozen rows core ss pos free hn hp dense long sub share safe)

end OnlineReachabilityPreservers.Detour
