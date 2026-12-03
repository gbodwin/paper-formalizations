import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import OnlineReachabilityPreservers.HalfSixIntervalPairMatching

/-! Conditional half-six regularization from a linear number of interval obstructions
or a linear matching bound on their constituent supports. -/

namespace OnlineReachabilityPreservers
open Finset
open scoped Sym2

private theorem large_independent_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      Fintype.card V ^ 2 ≤ S.card * (Fintype.card V + 2 * G.edgeFinset.card) := by
  classical
  obtain ⟨S, clique⟩ := Gᶜ.exists_isNClique_cliqueNum
  refine ⟨S, (SimpleGraph.isClique_compl (G := G)).mp clique.isClique, ?_⟩
  have free : Gᶜ.CliqueFree (S.card + 1) := by
    intro T larger
    have bound := larger.isClique.card_le_cliqueNum
    rw [larger.card_eq, ← clique.card_eq] at bound
    omega
  let N := Fintype.card V
  let A := S.card
  let E := G.edgeFinset.card
  let F := Gᶜ.edgeFinset.card
  have total : E + F = N.choose 2 := by
    change G.edgeFinset.card + Gᶜ.edgeFinset.card = _
    have complete : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, sup_compl_eq_top]
    rw [← card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right),
      ← SimpleGraph.edgeFinset_sup, complete, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have extremal : 2 * A * F ≤ (A - 1) * N ^ 2 :=
    (Nat.mul_le_mul_left (2*A) free.card_edgeFinset_le).trans (SimpleGraph.mul_turanNumber_le)
  change N ^ 2 ≤ A * (N + 2 * E)
  by_cases empty : N = 0
  · simp [empty]
  have positive : 0 < N := Nat.pos_of_ne_zero empty
  have Apos : 0 < A := by
    have cardPos : Nonempty V := Fintype.card_pos_iff.mp positive
    let v : V := Classical.choice cardPos
    have one : Gᶜ.IsClique (({v} : Finset V) : Set V) := by
      simpa only [coe_singleton] using Gᶜ.isClique_singleton v
    have bound := one.card_le_cliqueNum
    change 1 ≤ S.card
    simpa only [card_singleton, ← clique.card_eq] using bound
  have doubled : 2 * (N.choose 2) + N = N ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have pred : N - 1 + 1 = N := by omega
    have product := congrArg (N * ·) pred
    rw [Nat.mul_add, Nat.mul_one] at product
    simpa only [pow_two] using product
  have scaled := congrArg (fun x => A * (2*x + N)) total
  rw [doubled] at scaled
  have aPred : A - 1 + 1 = A := by omega
  have expand := congrArg (fun x => x * N ^ 2) aPred
  rw [Nat.add_mul, Nat.one_mul] at expand
  have distribute : A * (2 * (E + F) + N) = A * (N + 2 * E) + 2 * A * F := by ring
  rw [distribute] at scaled
  omega

/-- A small set of cell pairs covers forbidden sets by containing a pair in each. -/
theorem finite_hitting_set_of_linear_pair_cover {U : Type*} [DecidableEq U]
    (ground : Finset U) (family : Finset (Finset U)) (K : ℕ)
    (edges : Finset (Sym2 ground))
    (cover : ∀ s ∈ family, ∃ (a b : ground), a.val ∈ s ∧ b.val ∈ s ∧ a ≠ b ∧ s(a,b) ∈ edges)
    (count : edges.card ≤ K * ground.card) :
    ∃ deleted ⊆ ground, (∀ s ∈ family, (s ∩ deleted).Nonempty) ∧
      ground.card ≤ (2 * K + 1) * (ground.card - deleted.card) := by
  classical
  let G := SimpleGraph.fromEdgeSet (edges : Set (Sym2 ground))
  let _ : Fintype G.edgeSet := G.fintypeEdgeSet
  have graphCount : G.edgeFinset.card ≤ K * ground.card := by
    apply (card_le_card (t := edges) ?_).trans count
    intro e on
    have h := SimpleGraph.mem_edgeFinset.mp on
    rw [show G = SimpleGraph.fromEdgeSet (edges : Set (Sym2 ground)) from rfl,
      SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  obtain ⟨I, indep, large⟩ := large_independent_finset G
  let keep := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have keepSub : keep ⊆ ground := by
    intro cell on
    obtain ⟨x, _, rfl⟩ := mem_map.mp on
    exact x.property
  let deleted := ground \ keep
  refine ⟨deleted, sdiff_subset, ?_, ?_⟩
  · intro s on
    obtain ⟨a, b, left, right, ne, paired⟩ := cover s on
    by_contra! missed
    have inside {x : ground} (mem : x.val ∈ s) : x ∈ I := by
      have kept : x.val ∈ keep := by
        by_contra absent
        have hit : x.val ∈ s ∩ deleted := mem_inter.mpr ⟨mem, mem_sdiff.mpr ⟨x.property, absent⟩⟩
        exact notMem_empty _ (missed ▸ hit)
      obtain ⟨y, yMem, same⟩ := mem_map.mp kept
      exact (Subtype.ext same : y = x) ▸ yMem
    have adjacency : G.Adj a b := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨paired, ne⟩
    exact indep (inside left) (inside right) ne adjacency
  · have deletionCount : deleted.card = ground.card - keep.card :=
      card_sdiff_of_subset keepSub
    have keptCount : keep.card = I.card := card_map _
    have insideCount := card_le_card keepSub
    rw [deletionCount, Nat.sub_sub_self insideCount, keptCount]
    rw [Fintype.card_coe] at large
    have scale : ground.card + 2 * G.edgeFinset.card ≤ ground.card * (2 * K + 1) := by
      calc
        _ ≤ ground.card + 2 * (K * ground.card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ graphCount) _
        _ = _ := by ring
    by_cases empty : ground.card = 0
    · simp [empty]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero empty)
    calc
      ground.card * ground.card ≤ I.card * (ground.card + 2 * G.edgeFinset.card) := by
        simpa only [pow_two] using large
      _ ≤ I.card * (ground.card * (2 * K + 1)) := Nat.mul_le_mul_left _ scale
      _ = ground.card * ((2 * K + 1) * I.card) := by ring

/-- Choose one pair per forbidden set and keep a large independent set. -/
theorem finite_hitting_set_of_linear_count {U : Type*} [DecidableEq U]
    (ground : Finset U) (family : Finset (Finset U)) (K : ℕ)
    (supported : ∀ s ∈ family, s ⊆ ground) (pairs : ∀ s ∈ family, 2 ≤ s.card)
    (count : family.card ≤ K * ground.card) :
    ∃ deleted ⊆ ground, (∀ s ∈ family, (s ∩ deleted).Nonempty) ∧
      ground.card ≤ (2 * K + 1) * (ground.card - deleted.card) := by
  classical
  have existsPair (s : family) : ∃ (a b : ground), a.val ∈ s.val ∧ b.val ∈ s.val ∧ a ≠ b := by
    obtain ⟨a, aMem, b, bMem, ne⟩ := one_lt_card.mp (pairs s.val s.property)
    exact ⟨⟨a, supported s.val s.property aMem⟩, ⟨b, supported s.val s.property bMem⟩,
      aMem, bMem, fun equal => ne (congrArg Subtype.val equal)⟩
  choose a b pair using existsPair
  let edge (s : family) : Sym2 ground := s(a s, b s)
  let edges := (univ : Finset family).image edge
  refine finite_hitting_set_of_linear_pair_cover ground family K edges ?_ ?_
  · intro s on
    let f : family := ⟨s,on⟩
    exact ⟨a f, b f, (pair f).1, (pair f).2.1, (pair f).2.2, mem_image_of_mem edge (mem_univ f)⟩
  · calc
      edges.card ≤ (univ : Finset family).card := card_image_le
      _ = family.card := by simp
      _ ≤ _ := count

/-- A linear bound on the obstruction count or the maximum support-pair matching
allows an erasure that keeps a constant fraction of all occupied incidences. -/
theorem exists_halfSixInterval_cover_of_linear_obstructions {n p K : ℕ}
    (paths : Fin p → List (Fin n))
    (sparse : (halfSixIntervalRepairPatterns paths).card ≤ K * (pieceIncidences paths univ).card ∨
      ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
        chosen.card ≤ K * (pieceIncidences paths univ).card) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (pieceIncidences paths univ).card ≤
        (2 * K + 1) * ((pieceIncidences paths univ).card - deleted.card) := by
  classical
  let ground := pieceIncidences paths univ
  rcases sparse with count | matchingBound
  · obtain ⟨deleted, supported, hits, kept⟩ := finite_hitting_set_of_linear_count ground
      (halfSixIntervalRepairPatterns paths) K
      (fun _ on => halfSixIntervalRepairPatterns_supported on)
      (fun _ on => le_trans (by decide : 2 ≤ 6) (halfSixIntervalRepairPatterns_card_bounds on).1) count
    exact ⟨deleted, supported, (hits_halfSixIntervalRepairPatterns_iff paths _).mp hits, kept⟩
  · obtain ⟨A, B, chosen, left, right, cover, matching, size⟩ :=
      exists_bipartite_pair_cover_and_matching (halfSixIntervalRepairPairs paths)
    have cells (s : Finset (Fin p × Fin n)) (on : s ∈ A ∪ B) :
        2 ≤ s.card ∧ s ⊆ ground := by
      rcases mem_union.mp on with inA | inB
      · obtain ⟨pair, occurs, same⟩ := mem_image.mp (left inA)
        exact ⟨same ▸ le_trans (by decide : 2 ≤ 6)
          (halfSixIntervalRepairPairs_card_eq_six occurs).1.ge,
          same ▸ (halfSixIntervalRepairPairs_supported occurs).2.2.1⟩
      · obtain ⟨pair, occurs, same⟩ := mem_image.mp (right inB)
        exact ⟨same ▸ le_trans (by decide : 2 ≤ 6)
          (halfSixIntervalRepairPairs_card_eq_six occurs).2.ge,
          same ▸ (halfSixIntervalRepairPairs_supported occurs).2.2.2⟩
    have count : (A ∪ B).card ≤ K * ground.card :=
      (card_union_le A B).trans (size.le.trans (matchingBound chosen matching))
    obtain ⟨deleted, supported, hits, kept⟩ := finite_hitting_set_of_linear_count ground (A ∪ B) K
      (fun s on => (cells s on).2) (fun s on => (cells s on).1) count
    refine ⟨deleted, supported, (hits_halfSixIntervalRepairPatterns_iff paths _).mp ?_, kept⟩
    intro s on
    rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
    obtain ⟨pair, occurs, rfl⟩ := mem_image.mp on
    rcases cover pair occurs with inA | inB
    · exact (hits _ (mem_union_left _ inA)).mono (inter_subset_inter subset_union_left Subset.rfl)
    · exact (hits _ (mem_union_right _ inB)).mono (inter_subset_inter subset_union_right Subset.rfl)

/-- A family of occupied-cell pairs covers the interval obstructions
when every obstruction contains the two distinct cells of some pair. -/
def HalfSixIntervalCellPairCover {n p : ℕ} (paths : Fin p → List (Fin n))
    (edges : Finset (Sym2 (pieceIncidences paths univ))) : Prop :=
  ∀ cells ∈ halfSixIntervalRepairPatterns paths,
    ∃ (a b : pieceIncidences paths univ), a.val ∈ cells ∧ b.val ∈ cells ∧ a ≠ b ∧ s(a,b) ∈ edges

/-- A linear cell-pair cover gives the same retained fraction even when
the number of distinct obstructions or the support matching is large. -/
theorem exists_halfSixInterval_cover_of_linear_cell_pairs {n p K : ℕ}
    (paths : Fin p → List (Fin n)) (edges : Finset (Sym2 (pieceIncidences paths univ)))
    (cover : HalfSixIntervalCellPairCover paths edges)
    (count : edges.card ≤ K * (pieceIncidences paths univ).card) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (pieceIncidences paths univ).card ≤
        (2 * K + 1) * ((pieceIncidences paths univ).card - deleted.card) := by
  obtain ⟨deleted, supported, hits, kept⟩ := finite_hitting_set_of_linear_pair_cover
    (pieceIncidences paths univ) (halfSixIntervalRepairPatterns paths) K edges cover count
  exact ⟨deleted, supported, (hits_halfSixIntervalRepairPatterns_iff paths _).mp hits, kept⟩

private theorem linear_interval_erasure_budget {n p K : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) {deleted : Finset (Fin p × Fin n)}
    (supported : deleted ⊆ pieceIncidences paths univ)
    (kept : (pieceIncidences paths univ).card ≤
      (2 * K + 1) * ((pieceIncidences paths univ).card - deleted.card)) :
    let M := ∑ i, (paths i).length
    let C := (pieceIncidences paths univ ∩ deleted).card
    let q := (nonemptyTriangleRepairRows (erasePieceIncidences paths deleted)).card
    let r := 2 * (2 * K + 1)
    2 * M + r * C ≤ r * (M + q) := by
  dsimp only
  rw [inter_eq_right.mpr supported]
  have small := card_le_card supported
  rw [pieceIncidences_card simple univ] at kept small
  let M := ∑ i, (paths i).length
  let r := 2 * (2 * K + 1)
  change 2 * M + r * deleted.card ≤ r * (M + _)
  have doubled := Nat.mul_le_mul_left 2 kept
  change 2 * M ≤ 2 * ((2 * K + 1) * (M - deleted.card)) at doubled
  rw [← Nat.mul_assoc] at doubled
  calc
    2 * M + r * deleted.card ≤ r * (M - deleted.card) + r * deleted.card :=
      Nat.add_le_add_right doubled _
    _ = r * M := by rw [← Nat.mul_add, Nat.sub_add_cancel small]
    _ ≤ r * (M + _) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

local notation "Before" => SourceAudit.BeforeIn

/-- A linear interval obstruction bound suffices for indexed output-average
half-six regularization, with loss depending only on its coefficient. -/
theorem regularization_list_output_average_half_six_of_linear_interval_obstructions
    {n p K : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sparse : (halfSixIntervalRepairPatterns paths).card ≤ K * (∑ i, (paths i).length) ∨
      ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
        chosen.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, supported, cover, kept⟩ := exists_halfSixInterval_cover_of_linear_obstructions paths
    (by simpa only [pieceIncidences_card simple univ] using sparse)
  exact regularization_list_output_average_half_six_of_pre_pruning_interval_cover
    paths simple free deleted cover (linear_interval_erasure_budget paths simple supported kept) hn hp dense long

/-- The same linear obstruction test preserves distinct nonempty rows
and both ambient budgets in the output-average bound. -/
theorem regularization_literal_output_average_half_six_of_linear_interval_obstructions
    {n p K : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (sparse : (halfSixIntervalRepairPatterns paths).card ≤ K * (∑ i, (paths i).length) ∨
      ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
        chosen.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have simple (i : Fin p) := (valid i).2
  obtain ⟨deleted, supported, cover, kept⟩ := exists_halfSixInterval_cover_of_linear_obstructions paths
    (by simpa only [pieceIncidences_card simple univ] using sparse)
  exact regularization_literal_output_average_half_six_of_pre_pruning_interval_cover
    paths distinct valid free deleted cover (linear_interval_erasure_budget paths simple supported kept) hn hp dense

/-- A linear cell-pair cover yields the indexed output-average bound. -/
theorem regularization_list_output_average_half_six_of_linear_cell_pairs
    {n p K : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (edges : Finset (Sym2 (pieceIncidences paths univ)))
    (pairCover : HalfSixIntervalCellPairCover paths edges)
    (count : edges.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨deleted, supported, cover, kept⟩ := exists_halfSixInterval_cover_of_linear_cell_pairs
    paths edges pairCover (by simpa only [pieceIncidences_card simple univ] using count)
  exact regularization_list_output_average_half_six_of_pre_pruning_interval_cover
    paths simple free deleted cover (linear_interval_erasure_budget paths simple supported kept) hn hp dense long

/-- A linear cell-pair cover yields the distinct nonempty output-average bound. -/
theorem regularization_literal_output_average_half_six_of_linear_cell_pairs
    {n p K : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (edges : Finset (Sym2 (pieceIncidences paths univ)))
    (pairCover : HalfSixIntervalCellPairCover paths edges)
    (count : edges.card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have simple (i : Fin p) := (valid i).2
  obtain ⟨deleted, supported, cover, kept⟩ := exists_halfSixInterval_cover_of_linear_cell_pairs
    paths edges pairCover (by simpa only [pieceIncidences_card simple univ] using count)
  exact regularization_literal_output_average_half_six_of_pre_pruning_interval_cover
    paths distinct valid free deleted cover (linear_interval_erasure_budget paths simple supported kept) hn hp dense

end OnlineReachabilityPreservers
