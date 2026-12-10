import OnlineReachabilityPreservers.FiniteUniformFamilyAlteration
import OnlineReachabilityPreservers.HalfFiveProtectedDynamicRepair
import OnlineReachabilityPreservers.HalfSixJointPatternCount
import OnlineReachabilityPreservers.HighGirthRankedCoverOptimization

/-! On half-two-free rows, the seven-cell mixed rectangles are exactly
the incidence obstructions to one opposite partner per retained cell. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section Rectangles

variable {I V : Type*} [LinearOrder I] [DecidableEq V]

/-- Two distinct rows sharing two labels compare them in opposite directions. -/
theorem halfTwoFree_oppositeAtVertex_of_rectangle {rows : I → List V}
    (free : HalfBridgeFree (Before rows) 2) {i j : I} {x y : V}
    (ij : i ≠ j) (xy : x ≠ y) (xi : x ∈ rows i) (xj : x ∈ rows j)
    (yi : y ∈ rows i) (yj : y ∈ rows j) :
    OppositeAtVertex rows x i j := by
  rcases listBefore_total xi yi xy with f | f <;>
    rcases listBefore_total xj yj xy with b | b
  · exact (no_parallel_list_steps free le_rfl ij f b).elim
  · exact ⟨y,Or.inl ⟨f,b⟩⟩
  · exact ⟨y,Or.inr ⟨b,f⟩⟩
  · exact (no_parallel_list_steps free le_rfl ij f b).elim

/-- Once two distinct rows share two labels, no third row can have both. -/
theorem halfTwoFree_no_third_common_row {rows : I → List V}
    (free : HalfBridgeFree (Before rows) 2) {i j k : I} {x y : V}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (xy : x ≠ y)
    (xi : x ∈ rows i) (xj : x ∈ rows j) (xk : x ∈ rows k)
    (yi : y ∈ rows i) (yj : y ∈ rows j) (yk : y ∈ rows k) : False := by
  rcases listBefore_total xi yi xy with forward | backward
  · have reverseJ := (listBefore_total xj yj xy).resolve_left
      (no_parallel_list_steps free le_rfl ij forward)
    exact (listBefore_total xk yk xy).elim
      (no_parallel_list_steps free le_rfl ik forward)
      (no_parallel_list_steps free le_rfl jk reverseJ)
  · have forwardJ := (listBefore_total xj yj xy).resolve_right
      (no_parallel_list_steps free le_rfl ij backward)
    exact (listBefore_total xk yk xy).elim
      (no_parallel_list_steps free le_rfl jk forwardJ)
      (no_parallel_list_steps free le_rfl ik backward)

/-- Alignment of overlapping rectangles is equivalent to local opposite
partner uniqueness under half-two exclusion. -/
theorem halfTwoFree_rectanglesAligned_iff_unique_opposite_partners (rows : I → List V)
    (free : HalfBridgeFree (Before rows) 2) :
    IncidenceRectanglesAligned rows ↔ UniqueOppositePartnersAtVertices rows := by
  constructor
  · intro aligned x i j k ij ik
    have xi := ij.mem_both.1
    have xj := ij.mem_both.2
    have xk := ik.mem_both.2
    have neJ := ij.ne_rows
    have neK := ik.ne_rows
    have common {q : I} (opp : OppositeAtVertex rows x i q) :
        ∃ y, x ≠ y ∧ y ∈ rows i ∧ y ∈ rows q := by
      obtain ⟨y,⟨f,b⟩ | ⟨f,b⟩⟩ := opp
      · exact ⟨y,listBefore_ne f,f.2.1,b.1⟩
      · exact ⟨y,listBefore_ne f,b.1,f.2.1⟩
    obtain ⟨y,xy,yi,yj⟩ := common ij
    obtain ⟨z,xz,zi,zk⟩ := common ik
    rcases aligned xi neJ neK xy xz xj xk yi yj zi zk with same | labels
    · exact same
    · by_contra jk
      exact halfTwoFree_no_third_common_row free neJ neK jk xy xi xj xk yi yj (labels.symm ▸ zk)
  · intro unique i x xi j k y z ij ik xy xz xj xk yi yj zi zk
    exact Or.inl (unique
      (halfTwoFree_oppositeAtVertex_of_rectangle free ij xy xi xj yi yj)
      (halfTwoFree_oppositeAtVertex_of_rectangle free ik xz xi xk zi zk))

end Rectangles

/-- The same finite seven-cell family used in half-six cleaning
characterizes the deletions that produce a half-two-free partner-unique sublist. -/
theorem hits_mixedRectangleRepairPatterns_iff_unique_opposite_after_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (deleted : Finset (Fin p × Fin n)) :
    (∀ edge ∈ mixedRectangleRepairPatterns rows, (edge ∩ deleted).Nonempty) ↔
      UniqueOppositePartnersAtVertices (erasePieceIncidences rows deleted) := by
  have keptFree : HalfBridgeFree (Before (erasePieceIncidences rows deleted)) 2 :=
    localOrderAdmissible_of_sublist (half := true) simple (erasePieceIncidences_sublist rows deleted) free
  exact (hits_mixedRectangleRepairPatterns_iff rows deleted).trans
    ((hitsMixedRectangleUnions_iff_closed_blocks_after_erasure rows deleted).trans
      ((incidenceRectangleBlockCover_iff_aligned _).trans
        (halfTwoFree_rectanglesAligned_iff_unique_opposite_partners _ keptFree)))

/-- The sublist fitting threshold is exactly a mixed-rectangle hitting-set
budget for half-two-free input. -/
theorem halfTwoFree_partner_mass_iff_mixed_rectangle_budget {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) :
    let M := ∑ i, (rows i).length
    (∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
        UniqueOppositePartnersAtVertices kept ∧ 119*M ≤ 200*(∑ i, (kept i).length)) ↔
      ∃ deleted ⊆ pieceIncidences rows univ,
        (∀ edge ∈ mixedRectangleRepairPatterns rows, (edge ∩ deleted).Nonempty) ∧
        200*deleted.card ≤ 81*M := by
  dsimp only
  constructor
  · rintro ⟨kept,sub,unique,retained⟩
    obtain ⟨deleted,inside,same⟩ := exists_supported_erasePieceIncidences_eq_of_sublist rows kept simple sub
    have accounting := erasePieceIncidences_mass_add_loss simple univ deleted
    rw [inter_eq_right.mpr inside,same] at accounting
    exact ⟨deleted,inside,(hits_mixedRectangleRepairPatterns_iff_unique_opposite_after_erasure
      rows simple free deleted).mpr (same.symm ▸ unique),by omega⟩
  · rintro ⟨deleted,inside,hits,paid⟩
    have accounting := erasePieceIncidences_mass_add_loss simple univ deleted
    rw [inter_eq_right.mpr inside] at accounting
    refine ⟨erasePieceIncidences rows deleted,erasePieceIncidences_sublist rows deleted,
      (hits_mixedRectangleRepairPatterns_iff_unique_opposite_after_erasure rows simple free deleted).mp hits,?_⟩
    omega

/-- The overlap-first cover gives the original-average half-five witness
when the number of distinct mixed rectangle unions meets this budget. -/
theorem regularization_list_frozen_half_five_of_sparse_mixed_rectangles {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 1200*(mixedRectangleRepairPatterns rows).card ≤ 853*(∑ i, (rows i).length))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨deleted,supported,hits,cost⟩ := finite_hitting_set_card 6 (pieceIncidences rows univ)
    (mixedRectangleRepairPatterns rows) (fun _ => mixedRectangleRepairPatterns_supported)
    (fun _ on => (mixedRectangleRepairPatterns_card on).ge)
  have freeTwo : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  rw [pieceIncidences_card simple univ] at cost
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  exact (halfTwoFree_partner_mass_iff_mixed_rectangle_budget rows simple freeTwo).mpr
    ⟨deleted,supported,hits,by omega⟩

/-- The mixed-rectangle count guard also gives a distinct, nonempty family. -/
theorem regularization_literal_frozen_half_five_of_sparse_mixed_rectangles {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 1200*(mixedRectangleRepairPatterns rows).card ≤ 853*(∑ i, (rows i).length))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_sparse_mixed_rectangles rows
        (fun i => (valid i).2) free paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

/-- Fixed-size incidence sampling gives another sufficient mixed-rectangle
budget. Each seven-cell obstruction survives in exactly \((M-7).choose(s-7)\)
of the \(s\)-element samples. -/
theorem regularization_list_frozen_half_five_of_mixed_rectangle_sampling {n p s : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sampleFits : let M := ∑ i, (rows i).length
      7 ≤ s ∧ s ≤ M ∧ 119*M ≤ 200*s)
    (paid : let M := ∑ i, (rows i).length
      200*(mixedRectangleRepairPatterns rows).card * Nat.choose (M-7) (s-7) ≤
        Nat.choose M s * (200*s-119*M))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let ground := pieceIncidences rows univ
  let family := mixedRectangleRepairPatterns rows
  have mass : ground.card = M := pieceIncidences_card simple univ
  obtain ⟨low,upper,threshold⟩ := sampleFits
  change s ≤ M at upper
  change 119*M ≤ 200*s at threshold
  obtain ⟨kept,inside,avoid,count⟩ := exists_large_subset_avoiding_uniform_family ground family 7 s
    (by decide) low (mass.symm ▸ upper) (fun _ on => mixedRectangleRepairPatterns_supported on)
    (fun _ => mixedRectangleRepairPatterns_card)
  let deleted := ground \ kept
  have hits : ∀ edge ∈ family, (edge ∩ deleted).Nonempty := by
    intro edge on
    obtain ⟨cell,inEdge,outside⟩ := Finset.not_subset.mp (avoid edge on)
    exact ⟨cell,mem_inter.mpr ⟨inEdge,mem_sdiff.mpr
      ⟨mixedRectangleRepairPatterns_supported on inEdge,outside⟩⟩⟩
  rw [mass] at count
  change 200*family.card * Nat.choose (M-7) (s-7) ≤ Nat.choose M s * (200*s-119*M) at paid
  have scaled : Nat.choose M s * (200*(s-kept.card)) ≤ Nat.choose M s * (200*s-119*M) := by
    calc
      _ = 200*(Nat.choose M s * (s-kept.card)) := by ring
      _ ≤ 200*(family.card * Nat.choose (M-7) (s-7)) := Nat.mul_le_mul_left 200 count
      _ = 200*family.card * Nat.choose (M-7) (s-7) := by ring
      _ ≤ _ := paid
  have loss := Nat.le_of_mul_le_mul_left scaled (Nat.choose_pos upper)
  have budget : 200*deleted.card ≤ 81*M := by
    change 200*(ground \ kept).card ≤ _
    rw [card_sdiff_of_subset inside,mass]
    omega
  have freeTwo : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  exact (halfTwoFree_partner_mass_iff_mixed_rectangle_budget rows simple freeTwo).mpr
    ⟨deleted,sdiff_subset,hits,budget⟩

/-- The sampling guard also gives a distinct, nonempty family. -/
theorem regularization_literal_frozen_half_five_of_mixed_rectangle_sampling {n p s : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sampleFits : let M := ∑ i, (rows i).length
      7 ≤ s ∧ s ≤ M ∧ 119*M ≤ 200*s)
    (paid : let M := ∑ i, (rows i).length
      200*(mixedRectangleRepairPatterns rows).card * Nat.choose (M-7) (s-7) ≤
        Nat.choose M s * (200*s-119*M))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_mixed_rectangle_sampling rows
        (fun i => (valid i).2) free sampleFits paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
