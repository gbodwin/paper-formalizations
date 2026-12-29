import GreedyShortcuts.ChainExcessPotential
import GreedyShortcuts.ChainInternalRedundancy

/-! A phase-local accounting of EARLY recharges for the original
distance. Each important pair and each fixed threshold can enter and
leave the credit set at most once. This is an upper bound on resources,
with the lower bound on fresh phase progress left separate. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths ChainFirst Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

noncomputable def coveredHeads (H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact H.filter (fun e => label T.chains e.2 ≠ none)

theorem coveredHeads_subset (H : Finset (V × V)) : T.coveredHeads H ⊆ H := by
  unfold coveredHeads
  exact Finset.filter_subset _ _

theorem coveredHeads_monotone : Monotone T.coveredHeads := by
  intro H J h
  unfold coveredHeads
  exact Finset.filter_subset_filter _ h

theorem coveredHeads_insert_uncovered (e : V × V) (H : Finset (V × V))
    (he : label T.chains e.2 = none) : T.coveredHeads (insert e H) = T.coveredHeads H := by
  classical
  simp [coveredHeads,Finset.filter_insert,he]

noncomputable def thresholds (H : Finset (V × V)) (L : ℕ) : Finset ((V × V) × ℕ) := by
  classical
  exact (T.important.product (range L)).filter (fun pk => pk.2 < T.distance H pk.1.1 pk.1.2)

theorem thresholds_subset (H : Finset (V × V)) (L : ℕ) :
    T.thresholds H L ⊆ T.important.product (range L) := by
  unfold thresholds
  exact Finset.filter_subset _ _

theorem thresholds_antitone (L : ℕ) : Antitone (fun H => T.thresholds H L) := by
  classical
  intro H J h x hx
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm,ht.trans_le (T.distance_antitone x.1.1 x.1.2 h)⟩

theorem thresholds_card (H : Finset (V × V)) (L : ℕ) :
    (T.thresholds H L).card = ∑ p ∈ T.important,min L (T.distance H p.1 p.2) := by
  classical
  let A := fun (p : V × V) => (range (min L (T.distance H p.1 p.2))).image (Prod.mk p)
  have h (p : V × V) : (A p).card = min L (T.distance H p.1 p.2) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_range]
  have hdis : (T.important : Set (V × V)).PairwiseDisjoint A := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    exact hpq ((Prod.mk.inj he).1.symm)
  have hunion : T.thresholds H L = T.important.biUnion A := by
    ext pk
    rcases pk with ⟨p,k⟩
    simp [thresholds,A,Finset.mem_biUnion,Finset.mem_product,Finset.mem_image,
      and_left_comm, and_assoc]
  rw [hunion,Finset.card_biUnion hdis]
  simp only [h]

/-- Thresholds crossed by the full augmentation but not yet by its
covered-head subgraph. Both sets use the same original demand and source. -/
noncomputable def credits (H : Finset (V × V)) (L : ℕ) : Finset ((V × V) × ℕ) :=
  T.thresholds (T.coveredHeads H) L \ T.thresholds H L

theorem credit_changes_subset {H J : Finset (V × V)} (h : H ⊆ J) (L : ℕ) :
    T.credits J L \ T.credits H L ⊆ T.thresholds H L \ T.thresholds J L ∧
    T.credits H L \ T.credits J L ⊆
      T.thresholds (T.coveredHeads H) L \ T.thresholds (T.coveredHeads J) L := by
  have ha := T.thresholds_antitone L h
  have he := T.thresholds_antitone L (T.coveredHeads_monotone h)
  constructor
  · intro pk hpk
    obtain ⟨haveJ,notH⟩ := Finset.mem_sdiff.mp hpk
    obtain ⟨heJ,haJ⟩ := Finset.mem_sdiff.mp haveJ
    refine Finset.mem_sdiff.mpr ⟨?_,haJ⟩
    by_contra hh
    exact notH (Finset.mem_sdiff.mpr ⟨he heJ,hh⟩)
  · intro pk hpk
    obtain ⟨haveH,notJ⟩ := Finset.mem_sdiff.mp hpk
    obtain ⟨heH,haH⟩ := Finset.mem_sdiff.mp haveH
    exact Finset.mem_sdiff.mpr ⟨heH,fun hJ => notJ (Finset.mem_sdiff.mpr ⟨hJ,fun hj => haH (ha hj)⟩)⟩

/-- A shadow deletion clears a credit precisely if its threshold had already
been deleted from the full augmentation before the current move. -/
theorem cleared_credits_eq {H J : Finset (V × V)} (h : H ⊆ J) (L : ℕ) :
    T.credits H L \ T.credits J L =
      (T.thresholds (T.coveredHeads H) L \ T.thresholds (T.coveredHeads J) L) \ T.thresholds H L := by
  ext pk
  constructor
  · intro hp
    exact Finset.mem_sdiff.mpr ⟨(T.credit_changes_subset h L).2 hp,
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2⟩
  · simp only [credits,Finset.mem_sdiff]
    rintro ⟨⟨hH,hnJ⟩,hnA⟩
    exact ⟨⟨hH,hnA⟩,fun hJ => hnJ hJ.1⟩

/-- Raw threshold deletions and cleared credits in one move count exactly
the union of the two accounts' deletions in that move. -/
theorem move_threshold_payment {H J : Finset (V × V)} (h : H ⊆ J) (L : ℕ) :
    (T.thresholds H L \ T.thresholds J L).card + (T.credits H L \ T.credits J L).card =
      ((T.thresholds H L \ T.thresholds J L) ∪
        (T.thresholds (T.coveredHeads H) L \ T.thresholds (T.coveredHeads J) L)).card := by
  classical
  rw [T.cleared_credits_eq h L]
  let A := T.thresholds H L \ T.thresholds J L
  let B := T.thresholds (T.coveredHeads H) L \ T.thresholds (T.coveredHeads J) L
  change A.card + (B \ T.thresholds H L).card = (A ∪ B).card
  have hdis : Disjoint A (B \ T.thresholds H L) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hp).1
  rw [← Finset.card_union_of_disjoint hdis]
  congr 1
  ext p
  simp only [Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro (hp | ⟨hp,_⟩)
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (hp | hp)
    · exact Or.inl hp
    · by_cases hA : p ∈ T.thresholds H L
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hA,fun hJ => (Finset.mem_sdiff.mp hp).2
          (T.thresholds_antitone L (T.coveredHeads_subset J) hJ)⟩)
      · exact Or.inr ⟨hp,hA⟩

theorem credits_insert_uncovered (H : Finset (V × V)) (e : V × V) (L : ℕ)
    (he : label T.chains e.2 = none) :
    T.credits H L ⊆ T.credits (insert e H) L ∧
    T.credits (insert e H) L \ T.credits H L =
      T.thresholds H L \ T.thresholds (insert e H) L := by
  have hsub := T.thresholds_antitone L (Finset.subset_insert e H)
  have hcov := T.thresholds_antitone L (T.coveredHeads_subset H)
  constructor
  · intro pk hpk
    obtain ⟨hE,hA⟩ := Finset.mem_sdiff.mp hpk
    unfold credits
    rw [T.coveredHeads_insert_uncovered e H he]
    exact Finset.mem_sdiff.mpr ⟨hE,fun h => hA (hsub h)⟩
  · apply subset_antisymm (T.credit_changes_subset (Finset.subset_insert e H) L).1
    intro pk hpk
    obtain ⟨hA,hJ⟩ := Finset.mem_sdiff.mp hpk
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,fun he' => (Finset.mem_sdiff.mp he').2 hA⟩
    unfold credits
    rw [T.coveredHeads_insert_uncovered e H he]
    exact Finset.mem_sdiff.mpr ⟨hcov hA,hJ⟩

theorem credits_insert_internal (H : Finset (V × V)) (L : ℕ) {u v : V}
    (huv : Reachable T.G u v) {c : I}
    (hu : label T.chains u=some c) (hv : label T.chains v=some c) :
    T.credits (insert (u,v) H) L = T.credits H L := by
  classical
  have hE : T.coveredHeads (insert (u,v) H) = insert (u,v) (T.coveredHeads H) := by
    simp [coveredHeads,Finset.filter_insert,hv]
  have hA (X : Finset (V × V)) : T.thresholds (insert (u,v) X) L = T.thresholds X L := by
    ext pk
    simp [thresholds,T.distance_insert_internal_eq X huv hu hv]
  simp only [credits,hE,hA]

theorem credits_empty_of_all_covered (H : Finset (V × V)) (L : ℕ)
    (h : ∀ v, label T.chains v ≠ none) : T.credits H L = ∅ := by
  classical
  have hE : T.coveredHeads H = H := by
    ext e
    simp [coveredHeads,h e.2]
  simp only [credits,hE,Finset.sdiff_self]

/-- Count the disjoint successive removals from any shrinking finite set. -/
theorem total_deletions {A : Type*} [DecidableEq A] (F : ℕ → Finset A) (hF : Antitone F) (r : ℕ) :
    (∑ i ∈ range r,(F i \ F (i+1)).card) = (F 0).card-(F r).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,card_sdiff_of_subset (hF (Nat.le_succ _))]
    have h1 := card_le_card (hF (Nat.zero_le r))
    have h2 := card_le_card (hF (Nat.le_succ r))
    simp only [Nat.succ_eq_add_one] at h2 ⊢
    omega

/-- Bounds on actual new credits and recharges across every monotone
insertion history. These compare to two distinct threshold accounts,
one for all shortcuts and one for covered-head shortcuts. -/
theorem phase_threshold_budget (H : ℕ → Finset (V × V)) (hH : Monotone H) (L r : ℕ) :
    (∑ i ∈ range r,(T.credits (H (i+1)) L \ T.credits (H i) L).card) ≤
        (T.thresholds (H 0) L).card-(T.thresholds (H r) L).card ∧
    (∑ i ∈ range r,(T.credits (H i) L \ T.credits (H (i+1)) L).card) ≤
        (T.thresholds (T.coveredHeads (H 0)) L).card-(T.thresholds (T.coveredHeads (H r)) L).card := by
  constructor
  · rw [← total_deletions (fun i => T.thresholds (H i) L) ((T.thresholds_antitone L).comp_monotone hH)]
    exact Finset.sum_le_sum (fun i _ =>
      card_le_card (T.credit_changes_subset (hH (Nat.le_succ i)) L).1)
  · rw [← total_deletions (fun i => T.thresholds (T.coveredHeads (H i)) L)
      ((T.thresholds_antitone L).comp_monotone (T.coveredHeads_monotone.comp hH))]
    exact Finset.sum_le_sum (fun i _ =>
      card_le_card (T.credit_changes_subset (hH (Nat.le_succ i)) L).2)

theorem phase_recharge_bound (H : ℕ → Finset (V × V)) (hH : Monotone H) (L r : ℕ) :
    (∑ i ∈ range r,(T.credits (H i) L \ T.credits (H (i+1)) L).card) ≤ T.important.card*L := by
  refine (T.phase_threshold_budget H hH L r).2.trans ((Nat.sub_le _ _).trans ?_)
  calc
    _ ≤ (T.important.product (range L)).card :=
      card_le_card (T.thresholds_subset (T.coveredHeads (H 0)) L)
    _ = _ := by rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_range]

/-- The only sources of cleared credits are starting credits and the
credits created by raw threshold deletions. -/
theorem phase_credit_balance (H : ℕ → Finset (V × V)) (L r : ℕ) :
    (∑ i ∈ range r,(T.credits (H i) L \ T.credits (H (i+1)) L).card) + (T.credits (H r) L).card =
      (∑ i ∈ range r,(T.credits (H (i+1)) L \ T.credits (H i) L).card) + (T.credits (H 0) L).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h₁ := Finset.card_sdiff_add_card_inter (T.credits (H r) L) (T.credits (H (r+1)) L)
    have h₂ := Finset.card_sdiff_add_card_inter (T.credits (H (r+1)) L) (T.credits (H r) L)
    rw [Finset.inter_comm] at h₂
    omega

theorem thresholds_card_eq_potential {H : Finset (V × V)} {L : ℕ} (h : T.stopped L H) :
    (T.thresholds H L).card = T.potential H := by
  rw [T.thresholds_card]
  exact Finset.sum_congr rfl (fun p hp => min_eq_right (h p hp))

theorem phase_raw_and_recharge_bound_by_drop (H : ℕ → Finset (V × V)) (hH : Monotone H) (L r : ℕ)
    (hstart : T.stopped L (H 0)) :
    (∑ i ∈ range r, (T.potential (H i)-T.potential (H (i+1)) +
      (T.credits (H i) L \ T.credits (H (i+1)) L).card)) + (T.credits (H r) L).card ≤
      2*(T.potential (H 0)-T.potential (H r)) + (T.credits (H 0) L).card := by
  have hcard (i : ℕ) := T.thresholds_card_eq_potential (T.stopped_mono L (hH (Nat.zero_le i)) hstart)
  have htotal := total_deletions (fun i => T.thresholds (H i) L)
    ((T.thresholds_antitone L).comp_monotone hH) r
  have hstep (i : ℕ) :
      (T.thresholds (H i) L \ T.thresholds (H (i+1)) L).card =
        T.potential (H i)-T.potential (H (i+1)) := by
    rw [Finset.card_sdiff_of_subset (T.thresholds_antitone L (hH (Nat.le_succ i))),hcard,hcard]
  simp only [hstep,hcard] at htotal
  have hnew := (T.phase_threshold_budget H hH L r).1
  rw [hcard,hcard] at hnew
  rw [Finset.sum_add_distrib,htotal]
  have hbal := T.phase_credit_balance H L r
  omega

theorem phase_raw_and_recharge_bound (H : ℕ → Finset (V × V)) (hH : Monotone H) (L r : ℕ)
    (hstart : T.stopped L (H 0)) :
    (∑ i ∈ range r, (T.potential (H i)-T.potential (H (i+1)) +
      (T.credits (H i) L \ T.credits (H (i+1)) L).card)) ≤ 2*T.important.card*L := by
  have hraw (i : ℕ) := T.thresholds_card_eq_potential (T.stopped_mono L (hH (Nat.zero_le i)) hstart)
  have hcard (i : ℕ) : (T.thresholds (H i) L).card ≤ T.important.card*L := by
    have h := card_le_card (T.thresholds_subset (H i) L)
    rwa [Finset.product_eq_sprod,Finset.card_product,Finset.card_range] at h
  have hs : (∑ i ∈ range r,(T.potential (H i)-T.potential (H (i+1)))) ≤ T.important.card*L := by
    have he := total_deletions (fun i => T.thresholds (H i) L)
      ((T.thresholds_antitone L).comp_monotone hH) r
    have hstep (i : ℕ) :
        (T.thresholds (H i) L \ T.thresholds (H (i+1)) L).card =
          T.potential (H i)-T.potential (H (i+1)) := by
      rw [Finset.card_sdiff_of_subset (T.thresholds_antitone L (hH (Nat.le_succ i))),hraw,hraw]
    simp only [hstep,hraw] at he
    rw [he]
    exact (Nat.sub_le _ _).trans ((hraw 0) ▸ hcard 0)
  rw [Finset.sum_add_distrib]
  rw [two_mul,Nat.add_mul]
  exact Nat.add_le_add hs (T.phase_recharge_bound H hH L r)

end GreedyShortcuts.ChainDistance.Context
