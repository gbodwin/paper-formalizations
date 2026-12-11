import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit

/-! A support obstruction to turning half-bridge exclusion into full
exclusion by reordering the vertices of the same paths. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

private theorem before_or_reverse_of_mem {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i : I} {x y : V}
    (hx : x ∈ rows i) (hy : y ∈ rows i) (apart : x ≠ y) :
    Before rows i x y ∨ Before rows i y x := by
  rcases lt_or_gt_of_ne (fun eq => apart ((List.idxOf_inj hx).mp eq)) with first | last
  · exact Or.inl ⟨hx,hy,first⟩
  · exact Or.inr ⟨hy,hx,last⟩

/-- Two spokes meeting at a hub must point in opposite directions at
the hub when a third row contains both tips. -/
theorem full_three_opposite_spokes {I V : Type*} [DecidableEq V] {rows : I → List V}
    (free : BridgeFree (Before rows) 3) {center a b : I}
    (ab : a ≠ b) (aCenter : a ≠ center) (bCenter : b ≠ center)
    {x y hub : V} (apart : x ≠ y)
    (xc : x ∈ rows center) (yc : y ∈ rows center) :
    ¬ (Before rows a x hub ∧ Before rows b y hub) ∧
      ¬ (Before rows a hub x ∧ Before rows b hub y) := by
  have order := before_or_reverse_of_mem xc yc apart
  constructor
  · rintro ⟨xHub,yHub⟩
    rcases order with xy | yx
    · exact (free (by decide)).false (threeListBridge bCenter.symm aCenter ab xy yHub xHub)
    · exact (free (by decide)).false (threeListBridge aCenter.symm bCenter ab.symm yx xHub yHub)
  · rintro ⟨hubX,hubY⟩
    rcases order with xy | yx
    · exact (free (by decide)).false (threeListBridge aCenter ab.symm bCenter hubX xy hubY)
    · exact (free (by decide)).false (threeListBridge bCenter ab aCenter hubY yx hubX)

/-- If three distinct rows connect the hub to three different labels
on a fourth row, every local ordering has a full bridge through size three. -/
theorem not_full_three_of_three_spokes {I V : Type*} [DecidableEq V] {rows : I → List V}
    (center : I) (hub : V) (spoke : Fin 3 → I) (tip : Fin 3 → V)
    (spokeInj : Function.Injective spoke) (tipInj : Function.Injective tip)
    (other : ∀ i, spoke i ≠ center) (away : ∀ i, tip i ≠ hub)
    (onCenter : ∀ i, tip i ∈ rows center)
    (onSpoke : ∀ i, tip i ∈ rows (spoke i) ∧ hub ∈ rows (spoke i)) :
    ¬ BridgeFree (Before rows) 3 := by
  classical
  intro free
  let tag (i : Fin 3) : Bool := decide (Before rows (spoke i) (tip i) hub)
  have inj : Function.Injective tag := by
    intro i j equal
    by_contra apart
    obtain ⟨blockedIn,blockedOut⟩ := full_three_opposite_spokes free
      (fun same => apart (spokeInj same)) (other i) (other j)
      (fun same => apart (tipInj same)) (onCenter i) (onCenter j)
    have direction (a : Fin 3) := before_or_reverse_of_mem (onSpoke a).1 (onSpoke a).2 (away a)
    change decide (Before rows (spoke i) (tip i) hub) =
      decide (Before rows (spoke j) (tip j) hub) at equal
    rcases direction i with incoming | outgoing
    · rw [decide_eq_true incoming] at equal
      exact blockedIn ⟨incoming, of_decide_eq_true equal.symm⟩
    · rcases direction j with incoming | leaving
      · rw [decide_eq_true incoming] at equal
        have incomingHere : Before rows (spoke i) (tip i) hub := of_decide_eq_true equal
        exact lt_asymm outgoing.2.2 incomingHere.2.2
      · exact blockedOut ⟨outgoing,leaving⟩
  have impossible : 3 ≤ 2 := by simpa using Fintype.card_le_of_injective tag inj
  omega

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open BigOperators

/-- A path through three leaves and three spokes at a fourth label.
Its particular arrival and vertex orders avoid every half bridge. -/
def halfOnlySpokeRows : Fin 4 → List (Fin 4) :=
  ![[0,1],[1,3],[2,3,0],[1,2]]

local instance halfOnlySpokeBeforeDecidable {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

theorem halfOnlySpokeRows_simple_unique :
    (∀ i, (halfOnlySpokeRows i).Nodup) ∧
    ∀ i j, i ≠ j → ((halfOnlySpokeRows i).toFinset ∩ (halfOnlySpokeRows j).toFinset).card ≤ 1 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem halfOnlySpokeRows_halfFree (k : ℕ) :
    HalfBridgeFree (BeforeIn halfOnlySpokeRows) k :=
  halfFree_of_no_earlier_last_rainbow_prefix halfOnlySpokeRows (by decide +kernel) k

/-- Even arbitrary local order changes on exactly these supports cannot
give full exclusion through size three. -/
theorem halfOnlySpokeRows_no_full_three_on_same_supports
    (rows : Fin 4 → List (Fin 4)) (supports : ∀ i, (rows i).toFinset = (halfOnlySpokeRows i).toFinset) :
    ¬ BridgeFree (BeforeIn rows) 3 := by
  let spoke : Fin 3 → Fin 4 := ![0,3,1]
  let tip : Fin 3 → Fin 4 := ![0,2,3]
  have translate {i v} (on : v ∈ halfOnlySpokeRows i) : v ∈ rows i := by
    apply List.mem_toFinset.mp
    rw [supports i]
    exact List.mem_toFinset.mpr on
  exact not_full_three_of_three_spokes 2 1 spoke tip
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i => translate ((by decide +kernel : ∀ j, tip j ∈ halfOnlySpokeRows 2) i))
    (fun i => ⟨translate ((by decide +kernel : ∀ j, tip j ∈ halfOnlySpokeRows (spoke j)) i),
      translate ((by decide +kernel : ∀ j, 1 ∈ halfOnlySpokeRows (spoke j)) i)⟩)

private def trimmedSpokeRows : Fin 4 → List (Fin 4) :=
  ![[0,1],[1,3],[3,0],[1,2]]

set_option maxRecDepth 12000 in
private theorem trimmedSpokeRows_allFree (k : ℕ) : BridgeFree (BeforeIn trimmedSpokeRows) k :=
  fun d _ => isEmpty_bridge_of_rainbowSearch trimmedSpokeRows (by decide +kernel) d

/-- For this example, retaining the original row incidences while changing
their order would keep mass nine. The best full-free family on sub-supports
has mass eight, achieved by a single deletion. -/
theorem halfOnlySpokeRows_full_reordering_mass_exact :
    (∀ rows : Fin 4 → List (Fin 4), (∀ i, (rows i).Nodup) →
      (∀ i, (rows i).toFinset ⊆ (halfOnlySpokeRows i).toFinset) →
      BridgeFree (BeforeIn rows) 3 → (∑ i, (rows i).length) ≤ 8) ∧
    ∃ rows : Fin 4 → List (Fin 4), (∀ i, (rows i).Nodup) ∧
      (∀ i, (rows i).toFinset ⊆ (halfOnlySpokeRows i).toFinset) ∧
      (∀ k, BridgeFree (BeforeIn rows) k) ∧ (∑ i, (rows i).length) = 8 := by
  constructor
  · intro rows simple inside free
    by_contra! heavy
    have origSimple := halfOnlySpokeRows_simple_unique.1
    have lengths (i : Fin 4) : (rows i).length ≤ (halfOnlySpokeRows i).length := by
      rw [← List.toFinset_card_of_nodup (simple i), ← List.toFinset_card_of_nodup (origSimple i)]
      exact Finset.card_le_card (inside i)
    have unchanged (i : Fin 4) : (rows i).toFinset = (halfOnlySpokeRows i).toFinset := by
      apply Finset.eq_of_subset_of_card_le (inside i)
      rw [List.toFinset_card_of_nodup (simple i),List.toFinset_card_of_nodup (origSimple i)]
      by_contra! shorter
      have mass := Finset.sum_lt_sum (fun j _ => lengths j) ⟨i,Finset.mem_univ _,shorter⟩
      have original : (∑ j, (halfOnlySpokeRows j).length) = 9 := by decide +kernel
      rw [original] at mass
      omega
    exact halfOnlySpokeRows_no_full_three_on_same_supports rows unchanged free
  · exact ⟨trimmedSpokeRows,by decide +kernel,by decide +kernel,trimmedSpokeRows_allFree,by decide +kernel⟩

end OnlineReachabilityPreservers.SourceAudit
