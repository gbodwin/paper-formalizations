import Mathlib.Data.Finset.Sum
import OnlineReachabilityPreservers.HalfSixLowIncidencePruning

/-! Restore a finite incidence separator to a residual component and account
for the resulting connected ordered branches. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- Delete all incidences at the marked endpoints while keeping the ambient type. -/
def deleteIncidencesAt {A : Type*} (G : SimpleGraph A) (cut : Finset A) : SimpleGraph A where
  Adj x y := G.Adj x y ∧ x ∉ cut ∧ y ∉ cut
  symm := ⟨fun _ _ ⟨edge, hx, hy⟩ => ⟨edge.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private theorem deleteIncidencesAt_erase_delete {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (cut : Finset A) {u : A} (marked : u ∈ cut) :
    (deleteIncidencesAt G (cut.erase u)).deleteIncidenceSet u = deleteIncidencesAt G cut := by
  ext x y
  have away {a : A} : a ∉ cut ↔ a ∉ cut.erase u ∧ a ≠ u := by
    simp only [mem_erase]
    constructor
    · intro off
      exact ⟨fun hit => off hit.2, fun eq => off (eq.symm ▸ marked)⟩
    · rintro ⟨off, ne⟩ on
      exact off ⟨ne, on⟩
  change ((deleteIncidencesAt G (cut.erase u)).deleteIncidenceSet u).Adj x y ↔ _
  rw [SimpleGraph.deleteIncidenceSet_adj]
  change (G.Adj x y ∧ x ∉ cut.erase u ∧ y ∉ cut.erase u) ∧ x ≠ u ∧ y ≠ u ↔
    G.Adj x y ∧ x ∉ cut ∧ y ∉ cut
  rw [away, away]
  tauto

/-- If restoring any one cut endpoint reconnects that endpoint to the
residual component, the component has an original neighbor at each cut endpoint. -/
theorem finite_incidence_cut_contacts {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (cut : Finset A) {x : A} (outside : x ∉ cut)
    (route : ∀ u ∈ cut, (deleteIncidencesAt G (cut.erase u)).Reachable x u) :
    ∀ u ∈ cut, ∃ y, G.Adj u y ∧ (deleteIncidencesAt G cut).Reachable x y := by
  intro u marked
  obtain ⟨y, adjacent, seen⟩ := exists_contact_of_incidence_deletion (deleteIncidencesAt G (cut.erase u))
    (u := u) (x := x) (fun same => outside (same.symm ▸ marked)) (route u marked)
  rw [deleteIncidencesAt_erase_delete G cut marked] at seen
  exact ⟨y, adjacent.1, seen⟩

/-- Restoring a finite set of endpoints that each touch a connected
induced subgraph preserves connectivity. -/
theorem connected_induce_reattach_finset {A : Type*} (G : SimpleGraph A)
    {support : Set A} (core : (G.induce support).Connected) (cut : Finset A)
    (contacts : ∀ u ∈ cut, ∃ y ∈ support, G.Adj u y) :
    (G.induce ((cut : Set A) ∪ support)).Connected := by
  classical
  induction cut using Finset.induction_on with
  | empty =>
    have same : ((↑(∅ : Finset A) : Set A) ∪ support) = support := by
      ext w
      simp
    rwa [same]
  | @insert u marked absent ih =>
    have smaller := ih (fun w hw => contacts w (mem_insert_of_mem hw))
    obtain ⟨y, hy, step⟩ := contacts u (mem_insert_self u marked)
    have joined := connected_induce_reattach smaller
      (show y ∈ (marked : Set A) ∪ support from Or.inr hy) step
    have same : ((↑(insert u marked) : Set A) ∪ support) = insert u ((marked : Set A) ∪ support) := by
      ext w
      simp [or_assoc]
    rwa [same]

/-- A proper separator disconnects two endpoints that were not removed. -/
def IsIncidenceSeparator {A : Type*} (G : SimpleGraph A) (cut : Finset A) : Prop :=
  ∃ x y, x ∉ cut ∧ y ∉ cut ∧ ¬ (deleteIncidencesAt G cut).Reachable x y

private theorem reachable_avoids_deleted {A : Type*} {G : SimpleGraph A} {cut : Finset A}
    {x y : A} (outside : x ∉ cut) (route : (deleteIncidencesAt G cut).Reachable x y) : y ∉ cut := by
  obtain ⟨walk⟩ := route.symm
  cases walk with
  | nil => exact outside
  | cons edge _ => exact edge.2.1

/-- The residual components consist of the endpoints outside the cut. -/
noncomputable def finiteCutResidualComponents {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A) :
    Finset (deleteIncidencesAt G cut).ConnectedComponent := by
  classical
  exact univ.filter fun c => ∀ x ∈ c.supp, x ∉ cut

private theorem residualComponent_mem_iff {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A)
    (x : A) : (deleteIncidencesAt G cut).connectedComponentMk x ∈ finiteCutResidualComponents G cut ↔ x ∉ cut := by
  classical
  let H := deleteIncidencesAt G cut
  let c := H.connectedComponentMk x
  simp only [finiteCutResidualComponents, mem_filter, mem_univ, true_and]
  constructor
  · intro all
    exact all x ((c.mem_supp_iff x).mpr rfl)
  · intro outside y on
    exact reachable_avoids_deleted outside
      (SimpleGraph.ConnectedComponent.eq.mp ((c.mem_supp_iff y).mp on)).symm

/-- A separating cut has at least two residual components. -/
theorem two_le_finiteCutResidualComponents_of_separator {A : Type*} [Fintype A]
    {G : SimpleGraph A} {cut : Finset A} (proper : IsIncidenceSeparator G cut) :
    2 ≤ (finiteCutResidualComponents G cut).card := by
  obtain ⟨x, y, hx, hy, unreachable⟩ := proper
  exact one_lt_card.mpr ⟨_, (residualComponent_mem_iff G cut x).mpr hx,
    _, (residualComponent_mem_iff G cut y).mpr hy,
    fun same => unreachable (SimpleGraph.ConnectedComponent.eq.mp same)⟩

/-- The cut endpoints put back into a residual component. -/
noncomputable def finiteCutBranchEndpoints {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A)
    (c : (deleteIncidencesAt G cut).ConnectedComponent) : Finset A := by
  classical
  exact (univ.filter fun x => (deleteIncidencesAt G cut).connectedComponentMk x = c) ∪ cut

private theorem mem_finiteCutBranchEndpoints {A : Type*} [Fintype A] {G : SimpleGraph A} {cut : Finset A}
    {c : (deleteIncidencesAt G cut).ConnectedComponent} {x : A} :
    x ∈ finiteCutBranchEndpoints G cut c ↔ x ∈ c.supp ∨ x ∈ cut := by
  classical
  simp [finiteCutBranchEndpoints, SimpleGraph.ConnectedComponent.mem_supp_iff]

private theorem outside_cut_of_mem_residual {A : Type*} [Fintype A] {G : SimpleGraph A} {cut : Finset A}
    {c : (deleteIncidencesAt G cut).ConnectedComponent} (hc : c ∈ finiteCutResidualComponents G cut)
    {x : A} (hx : x ∈ c.supp) : x ∉ cut := by
  classical
  exact (mem_filter.mp hc).2 x hx

/-- Every branch of a minimum-cardinality cut induces a connected graph. -/
theorem finiteCutBranch_connected {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A)
    (minimum : ∀ smaller : Finset A, smaller.card < cut.card → ¬ IsIncidenceSeparator G smaller)
    {c : (deleteIncidencesAt G cut).ConnectedComponent} (hc : c ∈ finiteCutResidualComponents G cut) :
    (G.induce (finiteCutBranchEndpoints G cut c : Set A)).Connected := by
  classical
  have eq : (finiteCutBranchEndpoints G cut c : Set A) = (cut : Set A) ∪ c.supp := by
    ext x
    simp [mem_finiteCutBranchEndpoints, or_comm]
  rw [eq]
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have outside := outside_cut_of_mem_residual hc hx
  have route (u : A) (hu : u ∈ cut) : (deleteIncidencesAt G (cut.erase u)).Reachable x u := by
    by_contra absent
    exact minimum (cut.erase u) (card_erase_lt_of_mem hu)
      ⟨x, u, fun hit => outside (mem_of_mem_erase hit), notMem_erase _ _, absent⟩
  have sub : deleteIncidencesAt G cut ≤ G := fun _ _ edge => edge.1
  have core : (G.induce c.supp).Connected :=
    c.connected_toSimpleGraph.mono (fun _ _ edge => sub edge)
  apply connected_induce_reattach_finset G core cut
  intro u hu
  obtain ⟨y, link, seen⟩ := finite_incidence_cut_contacts G cut outside route u hu
  exact ⟨y, (c.mem_supp_iff y).mpr ((SimpleGraph.ConnectedComponent.eq.mpr seen).symm.trans
    ((c.mem_supp_iff x).mp hx)), link⟩

/-- Every edge belongs to some branch if a residual component exists. -/
theorem finiteCutBranch_covers_edge {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A)
    (nonempty : (finiteCutResidualComponents G cut).Nonempty) {x y : A} (edge : G.Adj x y) :
    ∃ c ∈ finiteCutResidualComponents G cut, x ∈ finiteCutBranchEndpoints G cut c ∧
      y ∈ finiteCutBranchEndpoints G cut c := by
  classical
  let H := deleteIncidencesAt G cut
  by_cases hx : x ∈ cut
  · by_cases hy : y ∈ cut
    · obtain ⟨c, hc⟩ := nonempty
      exact ⟨c, hc, mem_finiteCutBranchEndpoints.mpr (Or.inr hx), mem_finiteCutBranchEndpoints.mpr (Or.inr hy)⟩
    · use H.connectedComponentMk y, (residualComponent_mem_iff G cut y).mpr hy
      exact ⟨mem_finiteCutBranchEndpoints.mpr (Or.inr hx),
        mem_finiteCutBranchEndpoints.mpr (Or.inl ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl))⟩
  · let c := H.connectedComponentMk x
    have here : x ∈ c.supp := (c.mem_supp_iff x).mpr rfl
    refine ⟨c, (residualComponent_mem_iff G cut x).mpr hx, mem_finiteCutBranchEndpoints.mpr (Or.inl here), ?_⟩
    by_cases hy : y ∈ cut
    · exact mem_finiteCutBranchEndpoints.mpr (Or.inr hy)
    · exact mem_finiteCutBranchEndpoints.mpr (Or.inl (c.mem_supp_of_adj_mem_supp here ⟨edge, hx, hy⟩))

/-- No branch contains all endpoints when another residual component exists. -/
theorem finiteCutBranch_endpoint_count_lt {A : Type*} [Fintype A] {G : SimpleGraph A} {cut : Finset A}
    {c c' : (deleteIncidencesAt G cut).ConnectedComponent} (other : c' ∈ finiteCutResidualComponents G cut)
    (distinct : c' ≠ c) : (finiteCutBranchEndpoints G cut c).card < Fintype.card A := by
  classical
  obtain ⟨x, on⟩ := c'.nonempty_supp
  have missing : x ∉ finiteCutBranchEndpoints G cut c := by
    rw [mem_finiteCutBranchEndpoints]
    exact fun h => h.elim
      (fun opposite => distinct (((c'.mem_supp_iff x).mp on).symm.trans ((c.mem_supp_iff x).mp opposite)))
      (outside_cut_of_mem_residual other on)
  have proper : finiteCutBranchEndpoints G cut c ⊂ univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun same => missing (by rw [same]; exact mem_univ x)⟩
  simpa using card_lt_card proper

private theorem sum_tsub_le_tsub_sum {I : Type*} (parts : Finset I) (sizes : I → ℕ) (base : ℕ) :
    (∑ i ∈ parts, (sizes i - base)) ≤ (∑ i ∈ parts, sizes i) - base := by
  classical
  induction parts using Finset.induction_on with
  | empty => simp
  | @insert i rest absent ih =>
    rw [sum_insert absent, sum_insert absent]
    omega

/-- Restored cut endpoints may be repeated across branches. Allowing a
sufficient debit for the marked endpoints keeps the total side budget. -/
theorem finiteCutBranch_subtype_debits {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : SimpleGraph A) (cut : Finset A) (pick : B ↪ A) {t : ℕ} (small : cut.card ≤ t) :
    (∑ c ∈ finiteCutResidualComponents G cut,
      ((univ.filter fun b => pick b ∈ finiteCutBranchEndpoints G cut c).card - t)) ≤ Fintype.card B - t := by
  classical
  let owner := fun b : B => (deleteIncidencesAt G cut).connectedComponentMk (pick b)
  let marked : Finset B := univ.filter fun b => pick b ∈ cut
  let fiber := fun c => univ.filter fun b => owner b = c
  have mapped : marked.map pick ⊆ cut := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hb).2
  have markedSmall : marked.card ≤ t := by
    rw [← card_map pick]
    exact (card_le_card mapped).trans small
  have off (b : B) : owner b ∈ finiteCutResidualComponents G cut ↔ b ∉ marked := by
    simp [owner, marked, residualComponent_mem_iff]
  have total : (∑ c ∈ finiteCutResidualComponents G cut, (fiber c).card) = Fintype.card B - marked.card := by
    have filterEq : (univ.filter (fun b => owner b ∈ finiteCutResidualComponents G cut)) = univ \ marked := by
      ext b
      simp [off]
    rw [show (∑ c ∈ finiteCutResidualComponents G cut, (fiber c).card) =
      (univ.filter (fun b => owner b ∈ finiteCutResidualComponents G cut)).card from
        sum_card_fiberwise_eq_card_filter univ _ owner, filterEq,
      card_sdiff_of_subset (subset_univ marked), card_univ]
  calc
    _ = ∑ c ∈ finiteCutResidualComponents G cut, ((fiber c).card - (t - marked.card)) := by
      apply sum_congr rfl
      intro c selected
      have disjoint : Disjoint (fiber c) marked := by
        refine disjoint_left.mpr fun b on atCut => ?_
        have same : owner b = c := (mem_filter.mp on).2
        exact (off b).mp (same ▸ selected) atCut
      have selectedUnion : (univ.filter fun b => pick b ∈ finiteCutBranchEndpoints G cut c) = fiber c ∪ marked := by
        ext b
        simp [mem_finiteCutBranchEndpoints, fiber, marked, owner, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rw [selectedUnion, card_union_of_disjoint disjoint]
      omega
    _ ≤ (∑ c ∈ finiteCutResidualComponents G cut, (fiber c).card) - (t - marked.card) :=
      sum_tsub_le_tsub_sum _ _ _
    _ = _ := by rw [total]; omega

/-- A branch contains at least one endpoint beyond the restored cut. -/
theorem finiteCutBranch_card_gt_cut {A : Type*} [Fintype A] {G : SimpleGraph A} {cut : Finset A}
    {c : (deleteIncidencesAt G cut).ConnectedComponent}
    (hc : c ∈ finiteCutResidualComponents G cut) : cut.card < (finiteCutBranchEndpoints G cut c).card := by
  classical
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have outside := outside_cut_of_mem_residual hc hx
  have fits : insert x cut ⊆ finiteCutBranchEndpoints G cut c := by
    intro y on
    exact mem_finiteCutBranchEndpoints.mpr ((mem_insert.mp on).elim
      (fun eq => Or.inl (eq.symm ▸ hx)) Or.inr)
  have byOne := card_le_card fits
  rw [card_insert_of_notMem outside] at byOne
  omega

/-- Charging the restored endpoints once per branch accounts for at most
all original endpoints outside the cut. -/
theorem finiteCutBranch_total_debit {A : Type*} [Fintype A] (G : SimpleGraph A) (cut : Finset A) :
    (∑ c ∈ finiteCutResidualComponents G cut, ((finiteCutBranchEndpoints G cut c).card - cut.card)) ≤
      Fintype.card A - cut.card := by
  classical
  simpa using finiteCutBranch_subtype_debits G cut (Function.Embedding.refl A) (le_refl cut.card)

/-- The row and label budgets of an arbitrary finite cut branch. -/
noncomputable def finiteIncidenceBranchRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (cut : Finset (Fin p ⊕ Fin n)) (c : (deleteIncidencesAt (pathIncidenceGraph paths) cut).ConnectedComponent) :
    Finset (Fin p) := (finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c).toLeft

noncomputable def finiteIncidenceBranchLabels {n p : ℕ} (paths : Fin p → List (Fin n))
    (cut : Finset (Fin p ⊕ Fin n)) (c : (deleteIncidencesAt (pathIncidenceGraph paths) cut).ConnectedComponent) :
    Finset (Fin n) := (finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c).toRight

/-- A finite cut branch retains the ordered incidences in its rectangle. -/
noncomputable def finiteIncidenceBranchPaths {n p : ℕ} (paths : Fin p → List (Fin n))
    (cut : Finset (Fin p ⊕ Fin n)) (c : (deleteIncidencesAt (pathIncidenceGraph paths) cut).ConnectedComponent) :
    finiteIncidenceBranchRows paths cut c → List (finiteIncidenceBranchLabels paths cut c) :=
  restrictListPaths paths (finiteIncidenceBranchLabels paths cut c) (finiteIncidenceBranchRows paths cut c)

theorem finiteIncidenceBranch_card {n p : ℕ} (paths : Fin p → List (Fin n)) (cut : Finset (Fin p ⊕ Fin n))
    (c : (deleteIncidencesAt (pathIncidenceGraph paths) cut).ConnectedComponent) :
    (finiteIncidenceBranchLabels paths cut c).card + (finiteIncidenceBranchRows paths cut c).card =
      (finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c).card := by
  rw [add_comm]
  exact card_toLeft_add_card_toRight

/-- Each side pays at most the original budget after allowing `t` restored endpoints. -/
theorem finiteIncidenceBranch_debits {n p : ℕ} (paths : Fin p → List (Fin n))
    (cut : Finset (Fin p ⊕ Fin n)) {t : ℕ} (small : cut.card ≤ t) :
    (∑ c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut,
      ((finiteIncidenceBranchLabels paths cut c).card - t)) ≤ n - t ∧
    (∑ c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut,
      ((finiteIncidenceBranchRows paths cut c).card - t)) ≤ p - t := by
  classical
  have right c : (univ.filter fun j => (Function.Embedding.inr : Fin n ↪ (Fin p ⊕ Fin n)) j ∈
      finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c) = finiteIncidenceBranchLabels paths cut c := by
    ext j
    simp [finiteIncidenceBranchLabels]
  have left c : (univ.filter fun i => (Function.Embedding.inl : Fin p ↪ (Fin p ⊕ Fin n)) i ∈
      finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c) = finiteIncidenceBranchRows paths cut c := by
    ext i
    simp [finiteIncidenceBranchRows]
  exact ⟨by simpa only [right, Fintype.card_fin] using
      finiteCutBranch_subtype_debits (pathIncidenceGraph paths) cut Function.Embedding.inr small,
    by simpa only [left, Fintype.card_fin] using
      finiteCutBranch_subtype_debits (pathIncidenceGraph paths) cut Function.Embedding.inl small⟩

/-- The ordered restrictions cover all original incidences when the cut has
at least one residual component. A cut-to-cut incidence may be repeated. -/
theorem finiteIncidenceBranch_mass_cover {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (cut : Finset (Fin p ⊕ Fin n))
    (nonempty : (finiteCutResidualComponents (pathIncidenceGraph paths) cut).Nonempty) :
    (∑ i, (paths i).length) ≤ ∑ c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut,
      ∑ i, (finiteIncidenceBranchPaths paths cut c i).length := by
  classical
  let H := pathIncidenceGraph paths
  let parts := finiteCutResidualComponents H cut
  let cells := fun c => (pieceIncidences paths univ).filter
    (fun v => v.1 ∈ finiteIncidenceBranchRows paths cut c ∧ v.2 ∈ finiteIncidenceBranchLabels paths cut c)
  rw [← pieceIncidences_card simple univ]
  calc
    _ ≤ (parts.biUnion cells).card := by
      apply card_le_card
      rintro ⟨i, j⟩ here
      have edge : H.Adj (.inl i) (.inr j) := (mem_pieceIncidences.mp here).2
      obtain ⟨c, hc, hi, hj⟩ := finiteCutBranch_covers_edge H cut nonempty edge
      exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨here, mem_toLeft.mpr hi, mem_toRight.mpr hj⟩⟩
    _ ≤ ∑ c ∈ parts, (cells c).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro c _
      exact (incidence_mass_restrict_rectangle paths simple _ _).symm

/-- Each ordered branch of a smallest separator is connected. -/
theorem finiteIncidenceBranch_connected {n p : ℕ} (paths : Fin p → List (Fin n))
    (cut : Finset (Fin p ⊕ Fin n))
    (minimum : ∀ smaller : Finset (Fin p ⊕ Fin n), smaller.card < cut.card →
      ¬ IsIncidenceSeparator (pathIncidenceGraph paths) smaller)
    {c : (deleteIncidencesAt (pathIncidenceGraph paths) cut).ConnectedComponent}
    (hc : c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut) :
    (pathIncidenceGraph (finiteIncidenceBranchPaths paths cut c)).Connected := by
  apply incidenceRectangle_connected_of_induce
  have same : incidenceRectangleNodes (finiteIncidenceBranchLabels paths cut c) (finiteIncidenceBranchRows paths cut c) =
      (finiteCutBranchEndpoints (pathIncidenceGraph paths) cut c : Set (Fin p ⊕ Fin n)) := by
    ext (x | x) <;> simp [incidenceRectangleNodes, finiteIncidenceBranchLabels, finiteIncidenceBranchRows]
  rw [same]
  exact finiteCutBranch_connected _ cut minimum hc

/-- If a proper separator of the allowed size exists, one has minimum
cardinality among all proper separators. -/
theorem exists_minimum_incidenceSeparator {A : Type*} {G : SimpleGraph A} {t : ℕ}
    (someCut : ∃ cut : Finset A, cut.card ≤ t ∧ IsIncidenceSeparator G cut) :
    ∃ cut : Finset A, cut.card ≤ t ∧ IsIncidenceSeparator G cut ∧
      ∀ smaller : Finset A, smaller.card < cut.card → ¬ IsIncidenceSeparator G smaller := by
  classical
  have present : ∃ j : ℕ, ∃ cut : Finset A, cut.card = j ∧ IsIncidenceSeparator G cut := by
    obtain ⟨cut, _, proper⟩ := someCut
    exact ⟨cut.card, cut, rfl, proper⟩
  obtain ⟨cut, cardEq, proper⟩ := Nat.find_spec present
  obtain ⟨known, knownSmall, knownProper⟩ := someCut
  have fits : cut.card ≤ t := by
    rw [cardEq]
    exact (Nat.find_min' present ⟨known, rfl, knownProper⟩).trans knownSmall
  exact ⟨cut, fits, proper, fun other smaller separates =>
    (not_le_of_gt (cardEq ▸ smaller)) (Nat.find_min' present ⟨other, rfl, separates⟩)⟩

end OnlineReachabilityPreservers
