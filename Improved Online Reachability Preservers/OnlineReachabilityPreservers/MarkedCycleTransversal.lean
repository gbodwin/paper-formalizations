import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import OnlineReachabilityPreservers.MarkedComponentErasure

/-! Hit short pairs of rooted incidence cycles with an occupied mask.
The removed incidence can be anywhere in either cycle. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- A deleted incidence appears as an edge of the given walk. -/
def incidenceWalkHitsMask {I V : Type*} {paths : I → List V} {a b : I ⊕ V}
    (deleted : Finset (I × V)) (w : (pathIncidenceGraph paths).Walk a b) : Prop :=
  ∃ i v, (i, v) ∈ deleted ∧ s(Sum.inl i, Sum.inr v) ∈ w.edges

/-- Every edge-disjoint cycle pair at this root within the length budget
has an incidence on at least one of its two cycles in the mask. -/
def incidenceCyclePairMaskHitsAt {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p × Fin n)) (k : ℕ) (a : Fin p ⊕ Fin n) : Prop :=
  ∀ x y : (pathIncidenceGraph paths).Walk a a,
    x.IsCycle → y.IsCycle → Disjoint x.edgeSet y.edgeSet → x.length + y.length ≤ 2*k →
      incidenceWalkHitsMask deleted x ∨ incidenceWalkHitsMask deleted y

/-- A closed walk in an incidence graph always has even length. -/
theorem pathIncidenceGraph_closed_walk_even {I V : Type*} {paths : I → List V}
    {a : I ⊕ V} (w : (pathIncidenceGraph paths).Walk a a) : Even w.length := by
  let coloring : (pathIncidenceGraph paths).Coloring Bool :=
    Coloring.mk (Sum.elim (fun _ => false) (fun _ => true)) (by
      rintro (i|v) (j|x) link
      · exact link.elim
      · simp
      · simp
      · exact link.elim)
  exact (coloring.even_length_iff_congr w).mpr Iff.rfl

/-- At cutoff five, hitting all squares at a root hits every eligible
cycle pair at that root. At least one cycle must have length four. -/
theorem incidenceCyclePairMaskHitsAt_five_of_square_hits {n p : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)} {a : Fin p ⊕ Fin n}
    (hit : ∀ w : (pathIncidenceGraph paths).Walk a a,
      w.IsCycle → w.length = 4 → incidenceWalkHitsMask deleted w) :
    incidenceCyclePairMaskHitsAt paths deleted 5 a := by
  intro x y xc yc _ total
  have xLen := xc.three_le_length
  have yLen := yc.three_le_length
  obtain ⟨l, evenX⟩ := pathIncidenceGraph_closed_walk_even x
  obtain ⟨m, evenY⟩ := pathIncidenceGraph_closed_walk_even y
  have short : x.length = 4 ∨ y.length = 4 := by omega
  exact short.elim (fun h => Or.inl (hit x xc h)) (fun h => Or.inr (hit y yc h))

/-- No short pair survives at a root when the mask hits every original
pair there. The mask can meet a cycle away from the root. -/
theorem noShortCyclePairAt_erase_of_mask_hits {n p k : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)} {a : Fin p ⊕ Fin n}
    (hits : incidenceCyclePairMaskHitsAt paths deleted k a) :
    NoShortCyclePairAt (pathIncidenceGraph (erasePieceIncidences paths deleted)) k a := by
  let kept := erasePieceIncidences paths deleted
  have sub : pathIncidenceGraph kept ≤ pathIncidenceGraph paths := by
    rintro (i|v) (j|w) edge
    · exact edge
    · exact (mem_erasePieceIncidences.mp edge).1
    · exact (mem_erasePieceIncidences.mp edge).1
    · exact edge
  have noHit {u v} (w : (pathIncidenceGraph kept).Walk u v) :
      ¬ incidenceWalkHitsMask deleted (w.mapLe sub) := by
    rintro ⟨i, v, erased, edge⟩
    rw [Walk.edges_mapLe_eq_edges] at edge
    have adj := (pathIncidenceGraph kept).mem_edgeSet.mp (w.edges_subset_edgeSet edge)
    exact (mem_erasePieceIncidences.mp adj).2 erased
  intro x y xc yc separate
  by_contra! short
  have lengths : (x.mapLe sub).length + (y.mapLe sub).length ≤ 2*k :=
    by simpa only [Walk.length_mapLe] using short
  have apart : Disjoint (x.mapLe sub).edgeSet (y.mapLe sub).edgeSet :=
    by simpa only [Walk.edgeSet_mapLe_eq_edgeSet] using separate
  exact (hits (x.mapLe sub) (y.mapLe sub) (xc.mapLe sub) (yc.mapLe sub) apart lengths).elim (noHit x) (noHit y)

private theorem component_card_le_one_of_no_edges {A : Type*} [Fintype A]
    {G : SimpleGraph A} (empty : ∀ x y, ¬ G.Adj x y) (c : G.ConnectedComponent) :
    (packingComponentVertices G c).card ≤ 1 := by
  obtain rfl : G = ⊥ := by ext x y; exact ⟨fun h => (empty x y h).elim, False.elim⟩
  induction c using ConnectedComponent.ind with
  | h a =>
    classical
    have contained : packingComponentVertices (⊥ : SimpleGraph A) ((⊥ : SimpleGraph A).connectedComponentMk a) ⊆ {a} := by
      intro b hb
      exact mem_singleton.mpr (reachable_bot.mp (ConnectedComponent.exact (mem_packingComponentVertices.mp hb)))
    exact (card_le_card contained).trans_eq (card_singleton _)

/-- Roots which still exceed their original packing width after erasure
must have all of their original short cycle pairs hit. -/
def incidenceCyclePairMaskFits {n p : ℕ} (paths : Fin p → List (Fin n))
    (k : ℕ) (deleted : Finset (Fin p × Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let kept := erasePieceIncidences paths deleted
  (∀ v, 4*M/n < (occurrences (fun i => (kept i).toFinset) v).card →
      incidenceCyclePairMaskHitsAt paths deleted k (.inr v)) ∧
    (∀ i, 4*M/p < (kept i).toFinset.card →
      incidenceCyclePairMaskHitsAt paths deleted k (.inl i))

/-- At cutoff five it suffices to hit all squares at roots whose
remaining incidences exceed the original widths. -/
theorem incidenceCyclePairMaskFits_five_of_square_hits {n p : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)}
    (hit : let M := ∑ i, (paths i).length
      let kept := erasePieceIncidences paths deleted
      (∀ v, 4*M/n < (occurrences (fun i => (kept i).toFinset) v).card →
        ∀ w : (pathIncidenceGraph paths).Walk (.inr v) (.inr v),
          w.IsCycle → w.length = 4 → incidenceWalkHitsMask deleted w) ∧
      (∀ i, 4*M/p < (kept i).toFinset.card →
        ∀ w : (pathIncidenceGraph paths).Walk (.inl i) (.inl i),
          w.IsCycle → w.length = 4 → incidenceWalkHitsMask deleted w)) :
    incidenceCyclePairMaskFits paths 5 deleted :=
  ⟨fun v large => incidenceCyclePairMaskHitsAt_five_of_square_hits (hit.1 v large),
    fun i large => incidenceCyclePairMaskHitsAt_five_of_square_hits (hit.2 i large)⟩

/-- A small occupied mask hitting the short cycle pairs at the roots
that still need splitting gives the frozen cleaning bounds. -/
theorem regularization_list_frozen_of_incidence_cycle_pair_mask {n p k retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (deleted : Finset (Fin p × Fin n)) (occupied : deleted ⊆ pieceIncidences paths univ)
    (fits : incidenceCyclePairMaskFits paths k deleted)
    (charge : let M := ∑ i, (paths i).length
      8*(retention+2)*M + 9*retention*deleted.card ≤ 9*retention*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let kept := erasePieceIncidences paths deleted
  have D : 1 ≤ (4*M/n)/4 := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr <| by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hn).mpr (Nat.mul_le_mul_left 4 dense)
  have L : 1 ≤ (4*M/p)/4 := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr <| by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left 4 long)
  refine regularization_list_frozen_of_occupied_component_mask paths simple allowed
    hn hp dense long deleted occupied ?_ ?_ charge
  · dsimp only
    intro v
    by_cases room : (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*M/n
    · exact Or.inl room
    · right
      intro c
      have free := noShortCyclePairAt_erase_of_mask_hits (fits.1 v (Nat.lt_of_not_ge room))
      refine (component_card_le_one_of_no_edges (G := markedDegreeGroupGraph kept k v) ?_ c).trans D
      rintro x y ⟨_, a, b, ac, bc, apart, small, _, _⟩
      exact (free a b ac bc apart).not_ge small
  · dsimp only
    intro i
    by_cases room : (kept i).toFinset.card ≤ 4*M/p
    · exact Or.inl room
    · right
      intro c
      have free := noShortCyclePairAt_erase_of_mask_hits (fits.2 i (Nat.lt_of_not_ge room))
      refine (component_card_le_one_of_no_edges (G := markedRowGroupGraph kept k i) ?_ c).trans L
      rintro x y ⟨_, a, b, ac, bc, apart, small, _, _⟩
      exact (free a b ac bc apart).not_ge small

/-- A mask of at most one eighteenth of the original mass suffices
for the factor-32 guarantee under the cycle-pair condition. -/
theorem regularization_list_frozen_of_small_incidence_cycle_pair_mask {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (deleted : Finset (Fin p × Fin n)) (occupied : deleted ⊆ pieceIncidences paths univ)
    (fits : incidenceCyclePairMaskFits paths k deleted)
    (small : 18*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_of_incidence_cycle_pair_mask paths simple allowed
    hn hp dense long deleted occupied fits ?_
  dsimp only
  omega

/-- The cycle-pair mask criterion also handles distinct nonempty simple
input and gives a distinct nonempty witness at cutoffs of at least two. -/
theorem regularization_literal_frozen_of_small_incidence_cycle_pair_mask
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (deleted : Finset (Fin p × Fin n)) (occupied : deleted ⊆ pieceIncidences paths univ)
    (fits : incidenceCyclePairMaskFits paths k deleted)
    (small : 18*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, retained, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 32)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_of_small_incidence_cycle_pair_mask
        paths (fun i => (valid i).2) allowed hn hp dense long deleted occupied fits small)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, retained, upper, caps⟩

/-- An original cycle pair avoids the mask exactly when it can
be transferred to the graph of the retained incidences. -/
theorem incidenceCyclePairMaskHitsAt_of_noShortCyclePairAt_erase {n p k : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)} {a : Fin p ⊕ Fin n}
    (free : NoShortCyclePairAt (pathIncidenceGraph (erasePieceIncidences paths deleted)) k a) :
    incidenceCyclePairMaskHitsAt paths deleted k a := by
  let kept := erasePieceIncidences paths deleted
  have transfer {u v} (w : (pathIncidenceGraph paths).Walk u v)
      (avoids : ¬ incidenceWalkHitsMask deleted w) :
      ∀ e ∈ w.edges, e ∈ (pathIncidenceGraph kept).edgeSet := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y edge
    have original := (pathIncidenceGraph paths).mem_edgeSet.mp (w.edges_subset_edgeSet edge)
    rcases x with i | x <;> rcases y with j | y
    · exact original.elim
    · exact (pathIncidenceGraph kept).mem_edgeSet.mpr
        (mem_erasePieceIncidences.mpr ⟨original, fun hd => avoids ⟨i, y, hd, edge⟩⟩)
    · exact (pathIncidenceGraph kept).mem_edgeSet.mpr
        (mem_erasePieceIncidences.mpr ⟨original, fun hd => avoids ⟨j, x, hd, Sym2.eq_swap ▸ edge⟩⟩)
    · exact original.elim
  intro x y xc yc apart size
  by_contra! avoids
  have noX := transfer x avoids.1
  have noY := transfer y avoids.2
  have long := free (x.transfer _ noX) (y.transfer _ noY) (xc.transfer noX) (yc.transfer noY)
    (by simpa only [Walk.edgeSet_transfer] using apart)
  rw [Walk.length_transfer, Walk.length_transfer] at long
  exact long.not_ge size

theorem incidenceCyclePairMaskHitsAt_iff_noShortCyclePairAt_erase {n p k : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)} {a : Fin p ⊕ Fin n} :
    incidenceCyclePairMaskHitsAt paths deleted k a ↔
      NoShortCyclePairAt (pathIncidenceGraph (erasePieceIncidences paths deleted)) k a :=
  ⟨noShortCyclePairAt_erase_of_mask_hits, incidenceCyclePairMaskHitsAt_of_noShortCyclePairAt_erase⟩

end OnlineReachabilityPreservers
