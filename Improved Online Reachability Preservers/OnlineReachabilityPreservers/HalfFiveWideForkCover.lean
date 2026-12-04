import OnlineReachabilityPreservers.HalfFiveWideJunctionCleaning
import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Cover wide opposite forks using any of their supporting incidences. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section ForkCover

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}

/-- The incidences used by two opposite comparisons at a shared vertex. -/
def oppositeForkIncidences (i j k : Fin p) (x y z : V) : Finset (Fin p × V) :=
  {(i,x),(j,x),(k,x),(i,y),(j,y),(i,z),(k,z)}

/-- Hit every pair of opposite comparisons through a wide-component
junction. The deleted incidence may sit on either comparison. -/
def WideOppositeForkCover (rows : Fin p → List V) (w : ℕ) (deleted : Finset (Fin p × V)) : Prop :=
  ∀ ⦃i j k : Fin p⦄ ⦃x y z : V⦄, w < (shortReturnRowComponent rows 4 i x).card →
    j ≠ k →
    (Before rows i x y ∧ Before rows j y x ∨ Before rows j x y ∧ Before rows i y x) →
    (Before rows i x z ∧ Before rows k z x ∨ Before rows k x z ∧ Before rows i z x) →
    (oppositeForkIncidences i j k x y z ∩ deleted).Nonempty

/-- Covering the wide forks is equivalent to preventing every junction
on a retained occurrence whose original component was overlong. -/
theorem wideOppositeForkCover_iff_no_retained_junction (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (w : ℕ) (deleted : Finset (Fin p × V)) :
    WideOppositeForkCover rows w deleted ↔
      ∀ i x, w < (shortReturnRowComponent rows 4 i x).card →
        ¬ OppositeJunction (erasePieceIncidences rows deleted) i x := by
  classical
  let kept := erasePieceIncidences rows deleted
  let sub := erasePieceIncidences_sublist rows deleted
  constructor
  · intro cover i x oldWide junction
    obtain ⟨j,k,different,ij,ik⟩ := junction
    have lift {i a b} (step : Before kept i a b) : Before rows i a b :=
      listBefore_of_sublist (simple i) (sub i) step
    have obstruction {i j x y} (reverse :
        Before kept i x y ∧ Before kept j y x ∨ Before kept j x y ∧ Before kept i y x) :
        (Before rows i x y ∧ Before rows j y x ∨ Before rows j x y ∧ Before rows i y x) ∧
        x ∈ kept i ∧ x ∈ kept j ∧ y ∈ kept i ∧ y ∈ kept j := by
      rcases reverse with ⟨left,right⟩ | ⟨left,right⟩
      · exact ⟨Or.inl ⟨lift left,lift right⟩,left.1,right.2.1,left.2.1,right.1⟩
      · exact ⟨Or.inr ⟨lift left,lift right⟩,right.2.1,left.1,right.1,left.2.1⟩
    obtain ⟨y,atY⟩ := ij
    obtain ⟨z,atZ⟩ := ik
    obtain ⟨origY,xi,xj,yi,yj⟩ := obstruction atY
    obtain ⟨origZ,_,xk,zi,zk⟩ := obstruction atZ
    obtain ⟨cell, hit⟩ := cover oldWide different origY origZ
    have removed := (mem_inter.mp hit).2
    have arms := (mem_inter.mp hit).1
    simp only [oppositeForkIncidences,mem_insert,mem_singleton] at arms
    rcases arms with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mem_erasePieceIncidences.mp xi).2 removed
    · exact (mem_erasePieceIncidences.mp xj).2 removed
    · exact (mem_erasePieceIncidences.mp xk).2 removed
    · exact (mem_erasePieceIncidences.mp yi).2 removed
    · exact (mem_erasePieceIncidences.mp yj).2 removed
    · exact (mem_erasePieceIncidences.mp zi).2 removed
    · exact (mem_erasePieceIncidences.mp zk).2 removed
  · intro safe i j k x y z wide different left right
    by_contra absent
    have carry {r a b} (step : Before rows r a b)
        (u : (r,a) ∈ oppositeForkIncidences i j k x y z)
        (v : (r,b) ∈ oppositeForkIncidences i j k x y z) : Before kept r a b := by
      have remain {c : V} (inRow : c ∈ rows r)
          (onFork : (r,c) ∈ oppositeForkIncidences i j k x y z) : c ∈ kept r :=
        mem_erasePieceIncidences.mpr ⟨inRow,fun erased => absent ⟨(r,c),mem_inter.mpr ⟨onFork,erased⟩⟩⟩
      exact (listBefore_sublist_iff (simple r) (sub r) (remain step.1 u) (remain step.2.1 v)).mpr step
    have xi : (i,x) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have xj : (j,x) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have xk : (k,x) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have yi : (i,y) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have yj : (j,y) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have zi : (i,z) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have zk : (k,z) ∈ oppositeForkIncidences i j k x y z := by simp [oppositeForkIncidences]
    have ij : OppositeAtVertex kept x i j := ⟨y,
      left.imp (fun ⟨ab,ba⟩ => ⟨carry ab xi yi,carry ba yj xj⟩)
        (fun ⟨ab,ba⟩ => ⟨carry ab xj yj,carry ba yi xi⟩)⟩
    have ik : OppositeAtVertex kept x i k := ⟨z,
      right.imp (fun ⟨ab,ba⟩ => ⟨carry ab xi zi,carry ba zk xk⟩)
        (fun ⟨ab,ba⟩ => ⟨carry ab xk zk,carry ba zi xi⟩)⟩
    exact safe i x wide ⟨j,k,different,ij,ik⟩

/-- A fork cover leaves a single partner throughout each component that
still exceeds the width. -/
theorem erasePieceIncidences_single_partner_of_wide_fork_cover (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (w : ℕ) (deleted : Finset (Fin p × V))
    (cover : WideOppositeForkCover rows w deleted) :
    ∃ partner, SinglePartnerLargeOppositeComponents (erasePieceIncidences rows deleted) w partner := by
  let kept := erasePieceIncidences rows deleted
  let sub := erasePieceIncidences_sublist rows deleted
  have safe := (wideOppositeForkCover_iff_no_retained_junction rows simple w deleted).mp cover
  apply singlePartnerLargeOppositeComponents_of_local_uniqueness kept
  intro i x wide j k ij ik
  by_contra different
  have oldWide := wide.trans_le (card_le_card (shortReturnRowComponent_subset_of_sublist simple sub 4 i x))
  exact safe i x oldWide ⟨j,k,different,ij,ik⟩

end ForkCover

/-- An incidence cover of the wide forks may replace the deletion of
every junction center. Its actual incidence cost and the high-degree
branching on the retained rows share the same quarter-mass budget. -/
theorem regularization_list_frozen_half_five_of_wide_fork_cover {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (deleted : Finset (Fin p × Fin n))
    (cover : WideOppositeForkCover rows (4*(∑ i, (rows i).length)/p) deleted)
    (few : let M := ∑ i, (rows i).length
      (pieceIncidences rows univ ∩ deleted).card +
        highDegreeBranchingCount (erasePieceIncidences rows deleted) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let kept := erasePieceIncidences rows deleted
  let sub := erasePieceIncidences_sublist rows deleted
  have keptSimple (i) := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) (k := 5) simple sub free
  have mass := erasePieceIncidences_mass_add_loss simple univ deleted
  change (∑ i, (kept i).length) + (pieceIncidences rows univ ∩ deleted).card = M at mass
  obtain ⟨partner,pure⟩ :=
    erasePieceIncidences_single_partner_of_wide_fork_cover rows simple (4*M/p) deleted cover
  change (pieceIncidences rows univ ∩ deleted).card + highDegreeBranchingCount kept (4*M/n) ≤ M/4 at few
  exact regularization_list_frozen_half_five_of_single_partner_large_components (M := M)
    kept keptSimple keptFree hn hp dense long (by omega) partner pure (by omega)

/-- The same fork-cover test for literal distinct nonempty systems. -/
theorem regularization_literal_frozen_half_five_of_wide_fork_cover {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (deleted : Finset (Fin p × Fin n))
    (cover : WideOppositeForkCover rows (4*(∑ i, (rows i).length)/p) deleted)
    (few : let M := ∑ i, (rows i).length
      (pieceIncidences rows univ ∩ deleted).card +
        highDegreeBranchingCount (erasePieceIncidences rows deleted) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 100*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 100) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_wide_fork_cover
        rows (fun i => (valid i).2) free hn hp dense long deleted cover few)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
