import OnlineReachabilityPreservers.FullMarkedQuarterCharge
import OnlineReachabilityPreservers.OppositePruningGain
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! Reverse-order row pairs on regular high-girth supports give dense
full-free quarter rectangles with large copied row component charge. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private def occupiedSquare {I V : Type*} {paths : I → List V} {i j : I} {u v : V}
    (iu : u ∈ paths i) (ju : u ∈ paths j) (jv : v ∈ paths j) (iv : v ∈ paths i) :
    (pathIncidenceGraph paths).Walk (.inl i) (.inl i) :=
  .cons (show (pathIncidenceGraph paths).Adj (.inl i) (.inr u) from iu)
    (.cons (show (pathIncidenceGraph paths).Adj (.inr u) (.inl j) from ju)
    (.cons (show (pathIncidenceGraph paths).Adj (.inl j) (.inr v) from jv)
    (.cons (show (pathIncidenceGraph paths).Adj (.inr v) (.inl i) from iv) .nil)))

private theorem occupiedSquare_isCycle {I V : Type*} {paths : I → List V} {i j : I} {u v : V}
    (rows : i ≠ j) (verts : u ≠ v)
    (iu : u ∈ paths i) (ju : u ∈ paths j) (jv : v ∈ paths j) (iv : v ∈ paths i) :
    (occupiedSquare iu ju jv iv).IsCycle := by
  unfold occupiedSquare
  rw [Walk.cons_isCycle_iff]
  constructor
  · rw [Walk.isPath_def]
    simp [rows.symm, verts]
  · simp [rows, verts]

theorem rootedCycleEdgePair_of_two_shared_pairs {I V : Type*} {paths : I → List V}
    {i j : I} (rows : i ≠ j) {u v x y : V}
    (uv : u ≠ v) (xy : x ≠ y) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y)
    (hi : ∀ a ∈ ({u,v,x,y} : Set V), a ∈ paths i)
    (hj : ∀ a ∈ ({u,v,x,y} : Set V), a ∈ paths j) {k : ℕ} (four : 4 ≤ k) :
    RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inl i)
      s(Sum.inl i, Sum.inr u) s(Sum.inl i, Sum.inr x) := by
  have hiu := hi u (by simp)
  have hiv := hi v (by simp)
  have hix := hi x (by simp)
  have hiy := hi y (by simp)
  have hju := hj u (by simp)
  have hjv := hj v (by simp)
  have hjx := hj x (by simp)
  have hjy := hj y (by simp)
  refine ⟨occupiedSquare hiu hju hjv hiv, occupiedSquare hix hjx hjy hiy,
    occupiedSquare_isCycle rows uv _ _ _ _, occupiedSquare_isCycle rows xy _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro e a b
    have a' : e ∈ (occupiedSquare hiu hju hjv hiv).edges := a
    have b' : e ∈ (occupiedSquare hix hjx hjy hiy).edges := b
    simp only [occupiedSquare, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at a' b'
    rcases a' with rfl | rfl | rfl | rfl <;>
      simp [ux, uy, vx, vy] at b'
  · simpa [occupiedSquare] using Nat.mul_le_mul_left 2 four
  · simp [occupiedSquare]
  · simp [occupiedSquare]

/-- A second row containing the first row's entire support forces
every pair of its vertices to be linked by the square-pair test. -/
theorem markedRowGroupGraph_eq_top_of_contained {I V : Type*} [DecidableEq V]
    {paths : I → List V} {i j : I} (rows : i ≠ j)
    (contained : (paths i).toFinset ⊆ (paths j).toFinset)
    (fourVertices : 4 ≤ (paths i).toFinset.card) {k : ℕ} (four : 4 ≤ k) :
    markedRowGroupGraph paths k i = ⊤ := by
  classical
  ext a b
  constructor
  · intro h
    exact h.1
  · intro ab
    have valueNe : a.val ≠ b.val := fun e => ab (Subtype.ext e)
    let pair : Finset V := {a.val,b.val}
    let extras := (paths i).toFinset \ pair
    have pairOn : pair ⊆ (paths i).toFinset := by
      intro v on
      rcases mem_insert.mp on with rfl | singleton
      · exact a.property
      · rw [mem_singleton] at singleton
        exact singleton ▸ b.property
    have pairCount : pair.card = 2 := by simp [pair, valueNe]
    have enough : 1 < extras.card := by
      dsimp [extras]
      rw [card_sdiff_of_subset pairOn, pairCount]
      omega
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp enough
    obtain ⟨uOn, uOff⟩ := mem_sdiff.mp hu
    obtain ⟨vOn, vOff⟩ := mem_sdiff.mp hv
    have au : a.val ≠ u := fun eq => uOff (eq ▸ mem_insert_self _ _)
    have av : a.val ≠ v := fun eq => vOff (eq ▸ mem_insert_self _ _)
    have bu : b.val ≠ u := fun eq => uOff (eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have bv : b.val ≠ v := fun eq => vOff (eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have covered : ∀ x ∈ ({a.val,u,b.val,v} : Set V), x ∈ paths i := by
      intro x on
      rcases Set.mem_insert_iff.mp on with rfl | rest
      · exact List.mem_toFinset.mp a.property
      rcases Set.mem_insert_iff.mp rest with rfl | rest
      · exact List.mem_toFinset.mp uOn
      rcases Set.mem_insert_iff.mp rest with rfl | last
      · exact List.mem_toFinset.mp b.property
      · rw [Set.mem_singleton_iff] at last
        exact last ▸ List.mem_toFinset.mp vOn
    exact ⟨ab, rootedCycleEdgePair_of_two_shared_pairs rows au bv valueNe av bu.symm uv
      covered (fun x on => List.mem_toFinset.mp (contained (List.mem_toFinset.mpr (covered x on)))) four⟩

/-- The large component from a fully overlapping pair already charges
the entire support size above the threshold. -/
theorem rowComponentOverflow_ge_of_contained {I V : Type*} [DecidableEq V]
    {paths : I → List V} {i j : I} (rows : i ≠ j)
    (contained : (paths i).toFinset ⊆ (paths j).toFinset)
    (fourVertices : 4 ≤ (paths i).toFinset.card) {k : ℕ} (four : 4 ≤ k) (limit : ℕ) :
    (paths i).toFinset.card - limit ≤ packingComponentOverflow (markedRowGroupGraph paths k i) limit := by
  classical
  rw [markedRowGroupGraph_eq_top_of_contained rows contained fourVertices four]
  obtain ⟨base, member⟩ := card_pos.mp (show 0 < (paths i).toFinset.card by omega)
  let G : SimpleGraph (paths i).toFinset := ⊤
  let c := G.connectedComponentMk ⟨base,member⟩
  have all : packingComponentVertices G c = univ := by
    apply eq_univ_of_forall
    intro a
    apply mem_packingComponentVertices.mpr
    apply ConnectedComponent.sound
    by_cases same : a = ⟨base,member⟩
    · subst a
      exact .refl _
    · exact (show G.Adj a ⟨base,member⟩ from same).reachable
  obtain ⟨drop, loss, sizes⟩ := exists_packingComponent_overflow_mask G limit
  have shrinking := sizes c
  rw [all, card_sdiff_of_subset (subset_univ drop), card_univ, Fintype.card_coe] at shrinking
  exact (show (paths i).toFinset.card - limit ≤ drop.card by omega).trans loss


/-- Number the two rows of each pair consecutively. -/
abbrev consecutivePairRowIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (n*2) := finProdFinEquiv

/-- If every pair of consecutive rows has the same support, its two
occurrences at any occupied vertex have consecutive ranks beginning at an even rank. -/
theorem pairedOccurrenceRanks {n : ℕ} {V : Type*} [DecidableEq V]
    (paths : Fin (n*2) → List V)
    (same : ∀ g, (paths (consecutivePairRowIndex n (g,0))).toFinset = (paths (consecutivePairRowIndex n (g,1))).toFinset)
    (g : Fin n) (v : V) (on : v ∈ paths (consecutivePairRowIndex n (g,0))) :
    let rows := occurrences (fun i => (paths i).toFinset) v
    ∃ r : ℕ, (predecessors rows (consecutivePairRowIndex n (g,0))).card = 2*r ∧
      (predecessors rows (consecutivePairRowIndex n (g,1))).card = 2*r+1 := by
  classical
  let label := consecutivePairRowIndex n
  let rows := occurrences (fun i => (paths i).toFinset) v
  let owners := occurrences (fun g => (paths (label (g,0))).toFinset) v
  have occurs (h : Fin n) (slot : Fin 2) : label (h,slot) ∈ rows ↔ h ∈ owners := by
    simp only [rows, owners, mem_occurrences]
    fin_cases slot
    · rfl
    · change v ∈ (paths (label (h,1))).toFinset ↔ v ∈ (paths (label (h,0))).toFinset
      rw [← same h]
  have first : predecessors rows (label (g,0)) =
      ((predecessors owners g) ×ˢ (univ : Finset (Fin 2))).map label.toEmbedding := by
    ext x
    obtain ⟨⟨h,a⟩,rfl⟩ := label.surjective x
    simp only [predecessors, mem_filter, mem_map_equiv, Equiv.symm_apply_apply,
      mem_product, mem_univ, and_true, occurs]
    have order : label (h,a) < label (g,0) ↔ h < g := by
      change a.val + 2*h.val < 0 + 2*g.val ↔ h.val < g.val
      have bound := a.isLt
      omega
    rw [order]
  have adjacent : predecessors rows (label (g,1)) =
      insert (label (g,0)) (predecessors rows (label (g,0))) := by
    ext x
    simp only [predecessors, mem_filter, mem_insert]
    have leftOn : label (g,0) ∈ rows := (occurs g 0).mpr
      (mem_occurrences.mpr (List.mem_toFinset.mpr on))
    have diff : (label (g,1)).val = (label (g,0)).val + 1 := by
      change 1 + 2*g.val = (0 + 2*g.val) + 1
      omega
    constructor
    · rintro ⟨member,before⟩
      by_cases eq : x = label (g,0)
      · exact Or.inl eq
      · right
        refine ⟨member, ?_⟩
        have neq : x.val ≠ (label (g,0)).val := fun h => eq (Fin.ext h)
        change x.val < (label (g,0)).val
        change x.val < (label (g,1)).val at before
        omega
    · rintro (rfl | ⟨member,before⟩)
      · exact ⟨leftOn, by change (label (g,0)).val < (label (g,1)).val; omega⟩
      · refine ⟨member,?_⟩
        change x.val < (label (g,1)).val
        change x.val < (label (g,0)).val at before
        omega
  have absent : label (g,0) ∉ predecessors rows (label (g,0)) := by simp [predecessors]
  refine ⟨(predecessors owners g).card, ?_, ?_⟩
  · rw [first, card_map, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
  · rw [adjacent, card_insert_of_notMem absent, first, card_map, card_product, card_univ,
      Fintype.card_fin, Nat.mul_comm (predecessors owners g).card]

/-- An even width preserves the equal copied supports of adjacent
pairs, because their two ranks lie in the same degree block. -/
theorem splitListVertices_paired_supports {n : ℕ} {V : Type*} [LinearOrder V]
    (paths : Fin (n*2) → List V)
    (same : ∀ g, (paths (consecutivePairRowIndex n (g,0))).toFinset = (paths (consecutivePairRowIndex n (g,1))).toFinset)
    (width : ℕ) (even : Even width) (positive : 0 < width) (g : Fin n) :
    ((splitListVertices paths width (consecutivePairRowIndex n (g,0))).toFinset) =
      ((splitListVertices paths width (consecutivePairRowIndex n (g,1))).toFinset) := by
  let label := consecutivePairRowIndex n
  let original (i : Fin (n*2)) := (paths i).toFinset
  have sameOriginal : original (label (g,0)) = original (label (g,1)) := same g
  have copies (v : original (label (g,0))) :
      vertexCopy original width (label (g,0)) v =
        vertexCopy original width (label (g,1)) ⟨v.val, sameOriginal ▸ v.property⟩ := by
    obtain ⟨r, h₀, h₁⟩ := pairedOccurrenceRanks paths same g v.val (List.mem_toFinset.mp v.property)
    obtain ⟨w, equal⟩ := even
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Fin.ext
    change (predecessors (occurrences original v.val) (label (g,0))).card / width =
      (predecessors (occurrences original v.val) (label (g,1))).card / width
    change (predecessors (occurrences original v.val) (label (g,0))).card = 2*r at h₀
    change (predecessors (occurrences original v.val) (label (g,1))).card = 2*r+1 at h₁
    rw [h₀, h₁]
    have div : 2*r / width = (2*r+1) / width := by
      have wd : width = 2*w := by omega
      rw [wd, show 2*r+1 = 1+2*r by omega]
      have wp : 0 < w := by omega
      rw [Nat.mul_div_mul_left _ _ (by decide)]
      calc
        r/w = ((1+2*r)/2)/w := by rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; simp
        _ = _ := by rw [Nat.div_div_eq_div_mul]
    exact div
  simp only [splitListVertices_toFinset]
  change splitVertices original width (label (g,0)) = splitVertices original width (label (g,1))
  ext x
  unfold splitVertices
  simp only [mem_map, mem_attach, true_and]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v.val,sameOriginal ▸ v.property⟩,(copies v).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v.val,sameOriginal.symm ▸ v.property⟩,copies ⟨v.val,sameOriginal.symm ▸ v.property⟩⟩


/-- Replace each simple regular support by two rows in opposite
directions. High incidence girth confines each possible full bridge to
one support, and row and degree regularity can be computed exactly. -/
theorem regular_full_free_reversed_row_pairs_of_support {N width k : ℕ}
    (supports : Fin N → List (Fin N)) (large : 2 ≤ width)
    (supportSimple : ∀ g, (supports g).Nodup) (lengths : ∀ g, (supports g).length = width)
    (regular : ∀ v, (occurrences (fun i => (supports i).toFinset) v).card = width)
    (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth) :
    ∃ paths : Fin (N*2) → List (Fin N),
      (∀ g side, (paths (consecutivePairRowIndex N (g,side))).toFinset = (supports g).toFinset) ∧
      (∀ i, (paths i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∀ i, (paths i).length = width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card = 2*width) ∧ listOutputAverageCaps paths := by
  classical
  let embed (g : Fin N) : Fin width ↪ Fin N :=
    ⟨fun i => (supports g).get (Fin.cast (lengths g).symm i), by
      intro i j eq
      exact (Fin.cast_injective _ ((supportSimple g).injective_get eq))⟩
  have covered g i : embed g i ∈ supports g := List.get_mem ..
  let Q := supportTemplateRows (oppositeRows width) embed
  let label := consecutivePairRowIndex N
  have vertices : Nonempty (Fin width) := ⟨⟨0, by omega⟩⟩
  have simple (i) : (Q i).Nodup := (oppositeRows_simple width _).map (embed _).injective
  have free : BridgeFree (SourceAudit.BeforeIn Q) k :=
    supportTemplateRows_fullFree (oppositeRows width) embed supports
      (oppositeRows_simple width) (oppositeRows_bridge_free width k) covered
      girth
  have templateLen (i : Fin 2) : (oppositeRows width i).length = width := by
    by_cases first : i = 0 <;> simp [oppositeRows, first]
  have rowLength (i) : (Q i).length = width := by simp [Q, supportTemplateRows, templateLen]
  have allVertices (i : Fin 2) (v : Fin width) : v ∈ oppositeRows width i := by
    by_cases first : i = 0
    · simp [oppositeRows, first]
    · rw [oppositeRows, ite_eq_right first]
      exact List.mem_ofFn.mpr ⟨v.rev, Fin.rev_rev _⟩
  have support (g : Fin N) (a : Fin 2) : (Q (label (g,a))).toFinset = (supports g).toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset]
    change v ∈ (oppositeRows width (label.symm (label (g,a))).2).map
      (embed (label.symm (label (g,a))).1) ↔ v ∈ supports g
    simp only [Equiv.symm_apply_apply, List.mem_map, allVertices, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact covered g x
    · intro on
      obtain ⟨i, eq⟩ := List.mem_iff_get.mp on
      exact ⟨Fin.cast (lengths g) i, by simpa [embed] using eq⟩
  have degree v : (occurrences (fun i => (Q i).toFinset) v).card = 2*width := by
    have arr : occurrences (fun i => (Q i).toFinset) v =
        ((occurrences (fun g => (supports g).toFinset) v) ×ˢ (univ : Finset (Fin 2))).map label.toEmbedding := by
      ext i
      obtain ⟨⟨g,a⟩,rfl⟩ := label.surjective i
      simp [mem_occurrences, support]
    rw [arr, card_map, card_product, card_univ, Fintype.card_fin, regular, Nat.mul_comm]
  have caps : listOutputAverageCaps Q := by
    apply listOutputAverageCaps_of_widths Q simple (2*width) width
    · intro v
      rw [degree, Nat.cast_mul]
      constructor
      · linarith [show (0 : ℝ) ≤ width by positivity]
      · norm_num
    · intro i
      rw [rowLength]
      constructor <;> linarith [show (0 : ℝ) ≤ width by positivity]
  exact ⟨Q, support, simple, free, rowLength, degree, caps⟩

/-- Put each regular high-girth support in two opposite orders. The
base support graph excludes short cycle pairs, and the doubled family
itself already has all four output-average caps. -/
theorem exists_regular_full_free_reversed_row_pairs (width k : ℕ) (large : 2 ≤ width) :
    ∃ n : ℕ, 0 < n ∧ ∃ base : Fin n → List (Fin n), ∃ paths : Fin (n*2) → List (Fin n),
      NoShortCyclePair (pathIncidenceGraph base) k ∧
      (∀ v, (occurrences (fun i => (base i).toFinset) v).card = width) ∧
      (∀ g side, (paths (consecutivePairRowIndex n (g,side))).toFinset = (base g).toFinset) ∧
      (∀ i, (paths i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∀ i, (paths i).length = width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card = 2*width) ∧ listOutputAverageCaps paths := by
  obtain ⟨N, positive, _, supports, _, valid, _, lengths, regular, girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth width k large
  have strong : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth :=
    (show ((2*k : ℕ) : ℕ∞) ≤ ((2*k+4 : ℕ) : ℕ∞) by exact_mod_cast (show 2*k ≤ 2*k+4 by omega)).trans_lt girth
  have baseFree : NoShortCyclePair (pathIncidenceGraph supports) k :=
    NoShortCyclePair.of_egirth
      ((show (k : ℕ∞) ≤ ((2*k+4 : ℕ) : ℕ∞) by exact_mod_cast (show k ≤ 2*k+4 by omega)).trans_lt girth)
  obtain ⟨paths, support, simple, free, length, degree, caps⟩ :=
    regular_full_free_reversed_row_pairs_of_support supports large (fun i => (valid i).2) lengths regular strong
  exact ⟨N, positive, supports, paths, baseFree, regular, support, simple, free, length, degree, caps⟩

/-- The marked component charge is large when regular rows have
identical supports in adjacent pairs at an even copying width. -/
theorem quarterCopiedRowCharge_ge_of_paired_supports {N width k : ℕ}
    (Q : Fin (N*2) → List (Fin N)) (positive : 0 < N) (large : 8 ≤ width)
    (even : Even width) (cutoff : 4 ≤ k)
    (simple : ∀ i, (Q i).Nodup) (rowLength : ∀ i, (Q i).length = width)
    (same : ∀ g, (Q (consecutivePairRowIndex N (g,0))).toFinset =
      (Q (consecutivePairRowIndex N (g,1))).toFinset) :
    7*(∑ i, (Q i).length) ≤ 8*quarterCopiedRowCharge Q k (4*N) (8*N) := by
  let label := consecutivePairRowIndex N
  have mass : (∑ i, (Q i).length) = N*2*width := by simp [rowLength, Nat.mul_assoc]
  let C := splitListVertices Q width
  let L := width/2
  have Dvalue : 2*(∑ i, (Q i).length)/(4*N) = width := by
    rw [mass, show 2*(N*2*width) = (4*N)*width by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have Lvalue : 2*(∑ i, (Q i).length)/(8*N) = L := by
    rw [mass, show 2*(N*2*width) = (4*N)*width by ring, show 8*N = (4*N)*2 by ring,
      Nat.mul_div_mul_left _ _ (by omega : 0 < 4*N)]
  have size (i) : (C i).toFinset.card = width := by
    rw [List.toFinset_card_of_nodup (splitListVertices_simple Q width i (simple i)), splitListVertices_length,
      rowLength]
  have copySame (g) : (C (label (g,0))).toFinset = (C (label (g,1))).toFinset :=
    splitListVertices_paired_supports Q same width even (by omega) g
  have one (i : Fin (N*2)) : width-L/4 ≤ packingComponentOverflow
      (markedRowGroupGraph C k i) (markedComponentLocalLimit (C i).toFinset.card L) := by
    obtain ⟨⟨g,side⟩,rfl⟩ := label.surjective i
    let other : Fin 2 := side.rev
    have different : label (g,side) ≠ label (g,other) := by
      intro e
      have sameSide := congrArg Prod.snd (label.injective e)
      fin_cases side <;> simp [other] at sameSide
    have shared : (C (label (g,side))).toFinset ⊆ (C (label (g,other))).toFinset := by
      fin_cases side
      · exact (copySame g).subset
      · exact (copySame g).symm.subset
    have bound := rowComponentOverflow_ge_of_contained different shared (by rw [size]; omega)
      cutoff (markedComponentLocalLimit (C (label (g,side))).toFinset.card L)
    simpa only [size, markedComponentLocalLimit, ite_eq_right (show ¬ width ≤ L by dsimp [L]; omega)]
      using bound
  have chargeLower : (N*2)*(width-L/4) ≤ quarterCopiedRowCharge Q k (4*N) (8*N) := by
    unfold quarterCopiedRowCharge
    dsimp only
    rw [Dvalue, Lvalue]
    unfold markedRowComponentOverflow
    calc
      _ = ∑ _ : Fin (N*2), (width-L/4) := by simp
      _ ≤ _ := sum_le_sum fun i _ => one i
  rw [mass]
  have factor : 7*width ≤ 8*(width-L/4) := by
    have q4 : 4*(L/4) ≤ L := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self L 4
    have q2 : 2*L ≤ width := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self width 2
    omega
  calc
    _ = (N*2)*(7*width) := by ring
    _ ≤ (N*2)*(8*(width-L/4)) := Nat.mul_le_mul_left _ factor
    _ = 8*((N*2)*(width-L/4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 8 chargeLower

/-- An arbitrarily dense full-free quarter rectangle can have large
unrepaired marked-row charge. Adjacent reverse rows keep equal
copied supports at every positive even degree width. -/
theorem exists_full_free_quarter_large_copied_row_charge (width k : ℕ)
    (large : 8 ≤ width) (even : Even width) (cutoff : 4 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n*2) → List (Fin n),
      (∀ i, (paths i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∀ i, (paths i).length = width) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card = 2*width) ∧
      listOutputAverageCaps paths ∧
      7*(∑ i, (paths i).length) ≤ 8*quarterCopiedRowCharge paths k (4*n) (8*n) := by
  obtain ⟨N, pos, base, paths, _, _, support, simple, free, length, degree, caps⟩ :=
    exists_regular_full_free_reversed_row_pairs width k (by omega)
  exact ⟨N, pos, paths, simple, free, length, degree, caps,
    quarterCopiedRowCharge_ge_of_paired_supports paths pos large even cutoff simple length
      (fun g => (support g 0).trans (support g 1).symm)⟩

end OnlineReachabilityPreservers
