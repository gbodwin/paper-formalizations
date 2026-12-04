import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.FullMarkedGroupedRowOrder
import OnlineReachabilityPreservers.HalfFiveDegreeRepair

/-! Identical supports on vertices already within the degree width
force a copied-row charge in every order. -/

namespace OnlineReachabilityPreservers

open Finset

/-- If the first row's vertices fit the degree cap before copying, a
containing row still contains its support after copying. -/
theorem splitListVertices_support_contained_of_low_degrees {n p : ℕ} {paths : Fin p → List (Fin n)} {D : ℕ} {i j : Fin p}
    (shared : ∀ v ∈ paths i, v ∈ paths j)
    (small : ∀ v ∈ paths i, (occurrences (fun u => (paths u).toFinset) v).card ≤ D) :
    (splitListVertices paths D i).toFinset ⊆ (splitListVertices paths D j).toFinset := by
  intro x mem
  have on : x ∈ splitListVertices paths D i := List.mem_toFinset.mp mem
  have old : x.fst ∈ paths i := (splitListVertices_project paths D i) ▸ List.mem_map_of_mem on
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp
    ((splitListVertices_project paths D j).symm ▸ shared x.fst old)
  have one : x.snd.val = 0 := by
    by_contra h
    exact (degree_width_lt_of_positive_block on (Nat.pos_of_ne_zero h)).not_ge (small x.fst old)
  have two : y.snd.val = 0 := by
    by_contra h
    exact (degree_width_lt_of_positive_block hy (Nat.pos_of_ne_zero h)).not_ge (eq.symm ▸ small x.fst old)
  have same : y = x := by
    refine Sigma.ext eq ?_
    cases x
    cases y
    cases eq
    exact heq_of_eq (Fin.ext (two.trans one.symm))
  exact List.mem_toFinset.mpr (same ▸ hy)

private theorem length_toFinset_card_of_copied {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    {paths : I → List V} (simple : ∀ i, (paths i).Nodup) (D : ℕ) (i : I) :
    (splitListVertices paths D i).toFinset.card = (paths i).length := by
  rw [List.toFinset_card_of_nodup (splitListVertices_simple paths D i (simple i)), splitListVertices_length]

/-- A row with an overlapping partner and low enough vertex degrees
keeps a large component after ordinary degree copying. -/
theorem quarterCopiedRowCharge_ge_of_low_degree_pairs
    {a b n p k d : ℕ} (paths : Fin b → List (Fin a))
    (simple : ∀ i, (paths i).Nodup) (bad : Finset (Fin b))
    (four : 4 ≤ k) (long : 4 ≤ d) :
    let m := ∑ i, (paths i).length
    let D := 2*m/n
    let L := 2*m/p
    L < d →
    (∀ i ∈ bad, (paths i).length = d ∧
      (∃ j ≠ i, ∀ v ∈ paths i, v ∈ paths j) ∧
      ∀ v ∈ paths i, (occurrences (fun u => (paths u).toFinset) v).card ≤ D) →
    bad.card*(d-L/4) ≤ quarterCopiedRowCharge paths k n p := by
  let m := ∑ i, (paths i).length
  let D := 2*m/n
  let L := 2*m/p
  let C := splitListVertices paths D
  change L < d → (∀ i ∈ bad, (paths i).length = d ∧
      (∃ j ≠ i, ∀ v ∈ paths i, v ∈ paths j) ∧
      ∀ v ∈ paths i, (occurrences (fun u => (paths u).toFinset) v).card ≤ D) → _
  intro width room
  have localBound (i) (on : i ∈ bad) :
      d-L/4 ≤ packingComponentOverflow (markedRowGroupGraph C k i)
        (markedComponentLocalLimit (C i).toFinset.card L) := by
    obtain ⟨length, ⟨j, diff, shared⟩, degree⟩ := room i on
    have subset := splitListVertices_support_contained_of_low_degrees shared degree
    have card : (C i).toFinset.card = d := (length_toFinset_card_of_copied simple D i).trans length
    have bound := rowComponentOverflow_ge_of_contained (paths := C) (k := k) diff.symm subset
      (card.symm ▸ long) four (markedComponentLocalLimit (C i).toFinset.card L)
    simpa only [card, markedComponentLocalLimit, ite_eq_right (Nat.not_le.mpr width)] using bound
  change bad.card*(d-L/4) ≤ ∑ i, packingComponentOverflow (markedRowGroupGraph C k i)
    (markedComponentLocalLimit (C i).toFinset.card L)
  calc
    _ = ∑ _ ∈ bad, (d-L/4) := by simp
    _ ≤ ∑ i ∈ bad, packingComponentOverflow (markedRowGroupGraph C k i)
      (markedComponentLocalLimit (C i).toFinset.card L) := sum_le_sum localBound
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- The lower bound from low-degree paired rows holds in every order. -/
theorem quarterCopiedRowCharge_ge_of_low_degree_pairs_in_any_order
    {a b n p k d : ℕ} (paths : Fin b → List (Fin a))
    (simple : ∀ i, (paths i).Nodup) (bad : Finset (Fin b))
    (four : 4 ≤ k) (long : 4 ≤ d) (order : Equiv.Perm (Fin b)) :
    let m := ∑ i, (paths i).length
    let D := 2*m/n
    let L := 2*m/p
    L < d →
    (∀ i ∈ bad, (paths i).length = d ∧
      (∃ j ≠ i, ∀ v ∈ paths i, v ∈ paths j) ∧
      ∀ v ∈ paths i, (occurrences (fun u => (paths u).toFinset) v).card ≤ D) →
    bad.card*(d-L/4) ≤ quarterCopiedRowCharge (paths ∘ order) k n p := by
  dsimp only
  intro width room
  let reordered := paths ∘ order
  have mass : (∑ i, (reordered i).length) = ∑ i, (paths i).length :=
    Equiv.sum_comp order (fun i => (paths i).length)
  have counts v : (occurrences (fun j => (reordered j).toFinset) v).card =
      (occurrences (fun j => (paths j).toFinset) v).card := by
    have h : occurrences (fun j => (reordered j).toFinset) v =
        (occurrences (fun j => (paths j).toFinset) v).map order.symm.toEmbedding := by
      ext i
      simp [reordered, mem_occurrences]
    rw [h, card_map]
  have expanded := quarterCopiedRowCharge_ge_of_low_degree_pairs (n := n) (p := p)
    reordered (fun i => simple (order i)) (bad.map order.symm.toEmbedding) four long
  change _ at expanded
  dsimp only at expanded
  rw [mass, card_map] at expanded
  apply expanded width
  intro i on
  obtain ⟨g,gBad,rfl⟩ := mem_map.mp on
  obtain ⟨length, ⟨j,diff,shared⟩, degree⟩ := room g gBad
  have atPair : ∃ t ≠ order.symm g, ∀ v ∈ reordered (order.symm g), v ∈ reordered t := by
    refine ⟨order.symm j, fun eq => diff (order.symm.injective eq), ?_⟩
    simpa only [reordered, Function.comp_apply, Equiv.apply_symm_apply] using shared
  refine ⟨?_, atPair, ?_⟩
  · simpa [reordered] using length
  · intro v present
    rw [counts]
    simpa [reordered] using degree v (by simpa [reordered] using present)


/-- A fitting quarter can already have full exclusion and the
output-average caps while every row order gives large copied-row
charge. The paired part fits the degree width before any copying. -/
theorem exists_full_free_quarter_large_copied_row_charge_in_every_order
    (width k : ℕ) (large : 4 ≤ width) (cutoff : 4 ≤ k) :
    ∃ N : ℕ, 0 < N ∧ ∃ paths : Fin (N*2+N) → List (Fin (N+N)),
      (∀ i, (paths i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∑ i, (paths i).length) = 8*N*width ∧ listOutputAverageCaps paths ∧
      ∀ order : Equiv.Perm (Fin (N*2+N)),
        5*(∑ i, (paths i).length) ≤ 24*quarterCopiedRowCharge (paths ∘ order) k (8*N) (24*N) := by
  classical
  obtain ⟨N, pos, _, fill, _, validFill, freeFill, lengthFill, degreeFill, girth, prefixes⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes (6*width) k (by omega)
  let base := fun i => (fill i).take width
  have simpleBase i : (base i).Nodup := (validFill i).2.take
  have lengthBase i : (base i).length = width := by
    simp [base, lengthFill, Nat.min_eq_left (show width ≤ 6*width by omega)]
  have degreeBase v : (occurrences (fun i => (base i).toFinset) v).card = width :=
    prefixes width (by omega) v
  have sub : pathIncidenceGraph base ≤ pathIncidenceGraph fill := by
    rintro (i|v) (j|u) on
    · exact on
    · exact List.mem_of_mem_take on
    · exact List.mem_of_mem_take on
    · exact on
  have girthBase : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph base).egirth := by
    have lower : ((2*k : ℕ) : ℕ∞) ≤ ((2*k+4 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2*k ≤ 2*k+4 by omega)
    exact (lower.trans_lt girth).trans_le (SimpleGraph.egirth_anti sub)
  obtain ⟨paired, supports, simplePaired, freePaired, lengthPaired, degreePaired, _⟩ :=
    regular_full_free_reversed_row_pairs_of_support base (by omega) simpleBase lengthBase degreeBase girthBase
  let Q := finSumListRows paired fill
  let rows := finSumFinEquiv (m := N*2) (n := N)
  let labels := finSumFinEquiv (m := N) (n := N)
  let left : Fin (N*2) ↪ Fin (N*2+N) := ⟨fun i => rows (.inl i), fun _ _ eq => Sum.inl.inj (rows.injective eq)⟩
  let right : Fin N ↪ Fin (N*2+N) := ⟨fun i => rows (.inr i), fun _ _ eq => Sum.inr.inj (rows.injective eq)⟩
  let bad := (univ : Finset (Fin (N*2))).map left
  have lc (i : Fin (N*2)) : Q (left i) = (paired i).map (fun v => labels (.inl v)) := by
    simp [Q, left, rows, labels, finSumListRows, sumListRows]
  have rc (i : Fin N) : Q (right i) = (fill i).map (fun v => labels (.inr v)) := by
    simp [Q, right, rows, labels, finSumListRows, sumListRows]
  have lengthLeft i : (Q (left i)).length = width := by rw [lc, List.length_map, lengthPaired]
  have lengthRight i : (Q (right i)).length = 6*width := by rw [rc, List.length_map, lengthFill]
  have simple i : (Q i).Nodup := by
    obtain ⟨case, rfl⟩ := rows.surjective i
    cases case with
    | inl i => exact lc i ▸ (simplePaired i).map (labels.injective.comp Sum.inl_injective)
    | inr i => exact rc i ▸ (validFill i).2.map (labels.injective.comp Sum.inr_injective)
  have free : BridgeFree (SourceAudit.BeforeIn Q) k :=
    finSumListRows_full_of_simple paired fill simplePaired (fun i => (validFill i).2) freePaired freeFill
  have mass : (∑ i, (Q i).length) = 8*N*width := by
    rw [← Equiv.sum_comp rows (fun i => (Q i).length), Fintype.sum_sum_type]
    change (∑ i, (Q (left i)).length)+(∑ j, (Q (right j)).length) = _
    simp only [lengthLeft, lengthRight, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have degreeLeft (v : Fin N) :
      (occurrences (fun j => (Q j).toFinset) (labels (.inl v))).card = 2*width := by
    have occ : occurrences (fun j => (Q j).toFinset) (labels (.inl v)) =
        (occurrences (fun i => (paired i).toFinset) v).map left := by
      ext i
      obtain ⟨case, rfl⟩ := rows.surjective i
      cases case with
      | inl i =>
          change left i ∈ _ ↔ left i ∈ _
          simp [mem_occurrences, lc, List.mem_map]
      | inr j =>
          change right j ∈ _ ↔ right j ∈ _
          simp only [mem_occurrences, List.mem_toFinset, rc, List.mem_map, labels.injective.eq_iff,
            Sum.inr_ne_inl, and_false, exists_false, false_iff]
          intro on
          obtain ⟨h, _, equal⟩ := mem_map.mp on
          exact Sum.inl_ne_inr (rows.injective equal)
    rw [occ, card_map, degreePaired]
  have degreeRight (v : Fin N) :
      (occurrences (fun j => (Q j).toFinset) (labels (.inr v))).card = 6*width := by
    have occ : occurrences (fun j => (Q j).toFinset) (labels (.inr v)) =
        (occurrences (fun i => (fill i).toFinset) v).map right := by
      ext i
      obtain ⟨case, rfl⟩ := rows.surjective i
      cases case with
      | inl i =>
          change left i ∈ _ ↔ left i ∈ _
          simp only [mem_occurrences, List.mem_toFinset, lc, List.mem_map, labels.injective.eq_iff,
            Sum.inl_ne_inr, and_false, exists_false, false_iff]
          intro on
          obtain ⟨h, _, equal⟩ := mem_map.mp on
          exact Sum.inr_ne_inl (rows.injective equal)
      | inr j =>
          change right j ∈ _ ↔ right j ∈ _
          simp [mem_occurrences, rc, List.mem_map]
    rw [occ, card_map, degreeFill]
  have nPos : (0 : ℝ) < N := Nat.cast_pos.mpr pos
  have avgD : ((∑ i, (Q i).length : ℕ) : ℝ) / Fintype.card (Fin (N+N)) = 4*width := by
    rw [mass, Fintype.card_fin]
    push_cast
    field_simp
    ring
  have avgL : ((∑ i, (Q i).length : ℕ) : ℝ) / Fintype.card (Fin (N*2+N)) = 8*width/3 := by
    rw [mass, Fintype.card_fin]
    push_cast
    field_simp
    ring
  have caps : listOutputAverageCaps Q := by
    unfold listOutputAverageCaps
    dsimp only
    rw [avgD, avgL]
    constructor
    · intro v
      obtain ⟨case,rfl⟩ := labels.surjective v
      cases case with
      | inl v => rw [degreeLeft]; push_cast; constructor <;> linarith [show (0 : ℝ) ≤ width by positivity]
      | inr v => rw [degreeRight]; push_cast; constructor <;> linarith [show (0 : ℝ) ≤ width by positivity]
    · intro i
      obtain ⟨case,rfl⟩ := rows.surjective i
      cases case with
      | inl i =>
          change (8*(width : ℝ)/3)/4 ≤ ((Q (left i)).length : ℝ) ∧
            ((Q (left i)).length : ℝ) ≤ 4*(8*(width : ℝ)/3)
          rw [lengthLeft]
          constructor <;> linarith [show (0 : ℝ) ≤ width by positivity]
      | inr i =>
          change (8*(width : ℝ)/3)/4 ≤ ((Q (right i)).length : ℝ) ∧
            ((Q (right i)).length : ℝ) ≤ 4*(8*(width : ℝ)/3)
          rw [lengthRight]
          push_cast
          constructor <;> linarith [show (0 : ℝ) ≤ width by positivity]
  refine ⟨N, pos, Q, simple, free, mass, caps, ?_⟩
  intro order
  have Dvalue : 2*(∑ i, (Q i).length)/(8*N) = 2*width := by
    rw [mass, show 2*(8*N*width) = (8*N)*(2*width) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have Lvalue : 2*(∑ i, (Q i).length)/(24*N) = 2*width/3 := by
    rw [mass, show 2*(8*N*width)=(8*N)*(2*width) by ring, show 24*N=(8*N)*3 by ring,
      Nat.mul_div_mul_left _ _ (by omega : 0 < 8*N)]
  have badCount : bad.card = N*2 := by simp [bad]
  have charge := quarterCopiedRowCharge_ge_of_low_degree_pairs_in_any_order
    (n := 8*N) (p := 24*N) Q simple bad cutoff large order
  dsimp only at charge
  rw [Dvalue, Lvalue, badCount] at charge
  have charged := charge (by omega) (by
    intro i on
    obtain ⟨j,_,rfl⟩ := mem_map.mp on
    obtain ⟨⟨g,s⟩,rfl⟩ := (consecutivePairRowIndex N).surjective j
    let label := consecutivePairRowIndex N
    let other := s.rev
    have diff : left (label (g,other)) ≠ left (label (g,s)) := by
      intro eq
      have sides := congrArg Prod.snd (label.injective (left.injective eq))
      fin_cases s <;> simp [other] at sides
    have same := (supports g s).trans (supports g other).symm
    refine ⟨lengthLeft _, ⟨left (label (g,other)), diff, ?_⟩, ?_⟩
    · intro v on
      rw [lc] at on ⊢
      obtain ⟨u,h,rfl⟩ := List.mem_map.mp on
      exact List.mem_map_of_mem (List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr h))
    · intro v on
      rw [lc] at on
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp on
      exact (degreeLeft u).le)
  rw [mass]
  have factor : 5*(8*width) ≤ 24*(2*(width-(2*width/3)/4)) := by
    have twice : 3*(2*width/3) ≤ 2*width := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (2*width) 3
    have four : 4*((2*width/3)/4) ≤ 2*width/3 := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (2*width/3) 4
    omega
  calc
    _ = N*(5*(8*width)) := by ring
    _ ≤ N*(24*(2*(width-(2*width/3)/4))) := Nat.mul_le_mul_left _ factor
    _ = 24*((N*2)*(width-(2*width/3)/4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 24 charged

end OnlineReachabilityPreservers
