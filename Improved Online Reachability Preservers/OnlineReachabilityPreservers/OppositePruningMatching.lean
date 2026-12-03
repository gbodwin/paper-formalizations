import OnlineReachabilityPreservers.CutConflictMatching
import OnlineReachabilityPreservers.OppositePruningComponents

/-! A matching certifies how many incidences opposite pruning discards. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The original rows meeting a vertex, with pruned path starts excluded. -/
noncomputable def oppositePruningNonStartSupport {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (v : V) : Finset (Fin p) :=
  (occurrences (fun i => (paths i).toFinset) v) \
    (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v)

/-- A set of rows meeting every reverse-partner edge on non-start support. -/
def OppositePruningPartnerCover {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (v : V) (cover : Finset (Fin p)) : Prop :=
  ∀ i ∈ oppositePruningNonStartSupport paths v, ∀ j ∈ oppositePruningNonStartSupport paths v,
    LaterReversePartner paths v i j → i∈cover ∨ j∈cover

/-- There is one matching edge per omitted incidence, directed from
a retained incidence that is not a pruned path start. -/
theorem removeOppositeIntersections_omitted_has_cut_matching {V : Type*} [DecidableEq V] {p k : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (large : 3≤k) (v : V) :
    let orig := occurrences (fun i => (paths i).toFinset) v
    let kept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
    ∃ matching : Finset (Fin p × Fin p), matching.card=(orig\kept).card ∧
      CutMatching (LaterReversePartner paths v) (oppositePruningNonStartSupport paths v) matching := by
  classical
  let orig := occurrences (fun i => (paths i).toFinset) v
  let kept := occurrences (fun i => (removeOppositeIntersections paths i).toFinset) v
  let starts := occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v
  obtain ⟨witness,injective,valid⟩ := exists_opposite_pruning_partner_matching paths simple free large v
  have present (i : Fin p) : i∈orig ↔ v∈paths i := by simp [orig,mem_occurrences]
  have retained (i : Fin p) : i∈kept ↔ v∈removeOppositeIntersections paths i := by simp [kept,mem_occurrences]
  have atStart (i : Fin p) : i∈starts ↔ v∈(removeOppositeIntersections paths i).take 1 := by
    simp [starts,mem_occurrences]
  have inside : kept⊆orig := fun i hi => (present i).mpr
    ((removeOppositeIntersections_sublist paths i).subset ((retained i).mp hi))
  have startsInside : starts⊆kept := fun i hi => (retained i).mpr
    ((List.take_sublist _ _).subset ((atStart i).mp hi))
  let omitted := orig\kept
  let labeled : omitted ↪ (Fin p × Fin p) :=
    ⟨fun i => (witness i,i.val), fun _ _ eq => Subtype.ext (congrArg Prod.snd eq)⟩
  let chosen := (orig\kept).attach.map labeled
  have count : chosen.card=(orig\kept).card := by simp [chosen]
  refine ⟨chosen,count,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    obtain ⟨left,edge⟩ := valid i
    obtain ⟨leftKept,leftNotStart⟩ := mem_sdiff.mp left
    obtain ⟨rightOrig,rightNotKept⟩ := mem_sdiff.mp i.property
    exact ⟨mem_sdiff.mpr ⟨inside leftKept,leftNotStart⟩,
      mem_sdiff.mpr ⟨rightOrig,fun start => rightNotKept (startsInside start)⟩,edge⟩
  · intro e he f hf different
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    obtain ⟨j,_,rfl⟩ := mem_map.mp hf
    have separate : i≠j := fun eq => different (congrArg labeled eq)
    have iKept : witness i∈kept := (mem_sdiff.mp (valid i).1).1
    have jKept : witness j∈kept := (mem_sdiff.mp (valid j).1).1
    have iRemoved : i.val∉kept := (mem_sdiff.mp i.property).2
    have jRemoved : j.val∉kept := (mem_sdiff.mp j.property).2
    apply disjoint_left.mpr
    intro x hx hy
    change x ∈ {witness i,i.val} at hx
    change x ∈ {witness j,j.val} at hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with equal | equal
    · exact separate (injective equal)
    · exact jRemoved (equal ▸ iKept)
    · exact iRemoved (equal.symm ▸ jKept)
    · exact separate (Subtype.ext equal)

/-- The non-start reverse-partner forest has an equal-size vertex
cover and matching on the original occurrences. -/
theorem exists_opposite_pruning_cover_and_matching {V : Type*} [DecidableEq V] {p k : ℕ}
    (paths : Fin p → List V) (free : HalfBridgeFree (Before paths) k) (large : 3≤k) (v : V) :
    ∃ cover ⊆ oppositePruningNonStartSupport paths v, ∃ matching : Finset (Fin p × Fin p),
      cover.card=matching.card ∧ OppositePruningPartnerCover paths v cover ∧
      CutMatching (LaterReversePartner paths v) (oppositePruningNonStartSupport paths v) matching :=
  exists_cut_cover_and_matching (LaterReversePartner paths v) Fin.val
    (fun {_ _} edge => edge.1) (fun {_ _ _} => laterReversePartner_unique free large) _

/-- Any cover of the non-start reverse-partner comparisons bounds the
number of discarded incidences. -/
theorem removeOppositeIntersections_mass_with_partner_covers {V : Type*}
    [Fintype V] [DecidableEq V] {p k : ℕ} (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) k) (large : 3≤k)
    (covers : V → Finset (Fin p))
    (covered : ∀ v, OppositePruningPartnerCover paths v (covers v)) :
    (∑ i, (paths i).length)≤(∑ i, (removeOppositeIntersections paths i).length)+(∑ v, (covers v).card) := by
  let orig (i : Fin p) := (paths i).toFinset
  let kept (i : Fin p) := (removeOppositeIntersections paths i).toFinset
  have oldLength (i : Fin p) : (orig i).card=(paths i).length := List.toFinset_card_of_nodup (simple i)
  have newLength (i : Fin p) : (kept i).card=(removeOppositeIntersections paths i).length :=
    List.toFinset_card_of_nodup ((removeOppositeIntersections_sublist paths i).nodup (simple i))
  have each (v : V) : (occurrences orig v).card≤(occurrences kept v).card+(covers v).card := by
    obtain ⟨matching,size,matched⟩ := removeOppositeIntersections_omitted_has_cut_matching paths simple free large v
    have bound := matched.card_le_cover (covers v) (covered v)
    have subset : occurrences kept v⊆occurrences orig v := by
      intro i hi
      have member := (mem_occurrences (marks := kept)).mp hi
      exact mem_occurrences.mpr (List.mem_toFinset.mpr
        ((removeOppositeIntersections_sublist paths i).subset (List.mem_toFinset.mp member)))
    have total := card_sdiff_add_card_eq_card subset
    change matching.card=(occurrences orig v\occurrences kept v).card at size
    omega
  have summed := sum_le_sum (fun v (_ : v∈(univ : Finset V)) => each v)
  rw [sum_add_distrib,sum_occurrences orig,sum_occurrences kept] at summed
  simpa only [oldLength,newLength] using summed

/-- If a family of vertex-wise covers leaves enough mass, the exact
crop charge gives a half-five witness within both budgets. -/
theorem regularization_list_frozen_half_five_of_partner_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p))
    (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (room : let M := ∑ i, (paths i).length
      let T := 2*(M-∑ v, (covers v).card)
      4*T^2+124*M*frozenLowerPeelCharge n p M<62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have kept := removeOppositeIntersections_mass_with_partner_covers paths simple free (by decide) covers covered
  have credit : 2*((∑ i, (paths i).length)-∑ v, (covers v).card)≤
      2*(∑ i, (removeOppositeIntersections paths i).length) := by omega
  exact regularization_list_frozen_half_five_of_pruned_mass_charge paths simple free hn hp dense long credit room

/-- The cover criterion also yields a distinct nonempty half-five
witness when the original rows are distinct and nonempty. -/
theorem regularization_literal_frozen_half_five_of_partner_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (covers : Fin n → Finset (Fin p))
    (covered : ∀ v, OppositePruningPartnerCover paths v (covers v))
    (room : let M := ∑ i, (paths i).length
      let T := 2*(M-∑ v, (covers v).card)
      4*T^2+124*M*frozenLowerPeelCharge n p M<62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_partner_covers paths (fun i => (valid i).2)
        free hn hp dense long covers covered room)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,allowed,retained,upper,caps⟩

end OnlineReachabilityPreservers
