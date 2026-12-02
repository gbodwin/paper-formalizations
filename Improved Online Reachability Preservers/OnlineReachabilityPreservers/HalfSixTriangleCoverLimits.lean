import OnlineReachabilityPreservers.HalfSixTriangleCover

/-! A four-row system outside the incidence-cover budget tests. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def coverChainBlock (g : Fin 3) : List (Fin 39) :=
  List.ofFn fun j : Fin 13 => ⟨g.val*13+j.val,by have a := g.isLt; have b := j.isLt; omega⟩

/-- Three successive reversed blocks on four rows. -/
def coverChainRows (i : Fin 4) : List (Fin 39) :=
  ![coverChainBlock 0,(coverChainBlock 0).reverse++coverChainBlock 1,
    (coverChainBlock 1).reverse++coverChainBlock 2,(coverChainBlock 2).reverse] i

private def coverChainHeight (river : Fin 4) (v : Fin 39) : ℕ :=
  let block := v.val/13
  let position := v.val%13
  if block+1=river.val then 14+position else
    if block=river.val then 13-position else if block<river.val then 0 else 13

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem coverChain_other_steps : ∀ r i : Fin 4, i≠r → ∀ x y : Fin 39,
    Before coverChainRows i x y → coverChainHeight r x≤coverChainHeight r y := by
  unfold SourceAudit.BeforeIn
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem coverChain_river_steps : ∀ r : Fin 4, ∀ x y : Fin 39,
    Before coverChainRows r x y → coverChainHeight r y<coverChainHeight r x := by
  unfold SourceAudit.BeforeIn
  decide

/-- No bridge of any size occurs. With a fixed river, every other
comparison is nondecreasing in height and the river strictly decreases. -/
theorem coverChainRows_fullFree (k : ℕ) : BridgeFree (Before coverChainRows) k := by
  intro d _
  refine ⟨fun b => ?_⟩
  have ordered : Monotone (coverChainHeight b.river ∘ b.vertex) :=
    Fin.monotone_iff_le_succ.mpr fun i =>
      coverChain_other_steps _ _ (b.river_ne_arc i).symm _ _ (b.arcStep i)
  exact (not_le_of_gt (coverChain_river_steps _ _ _ b.riverStep)) (ordered (Fin.zero_le _))

/-- The four original rows are distinct, nonempty and simple, with mass 78. -/
theorem coverChainRows_counts : Function.Injective coverChainRows ∧
    (∀ i, coverChainRows i≠[] ∧ (coverChainRows i).Nodup) ∧
    (∑ i, (coverChainRows i).length)=78 := by
  refine ⟨?_,by decide,by decide⟩
  intro i j equal
  exact (by decide : ∀ a b : Fin 4, coverChainRows a=coverChainRows b → a=b) i j equal

/-- The candidate kept lists retain every forward block and the least
vertex of each reversed block. -/
def coverChainPrunedRows (i : Fin 4) : List (Fin 39) :=
  (coverChainRows i).filter fun v => decide (v.val/13=i.val ∨ v.val%13=0)

private def coverChainHasOpposite (i : Fin 4) (v : Fin 39) : Prop :=
  ∃ (j : Fin 4) (u : Fin 39),
    j < i ∧ Before coverChainRows i v u ∧ Before coverChainPrunedRows j u v

private instance (i : Fin 4) (v : Fin 39) : Decidable (coverChainHasOpposite i v) := by
  unfold coverChainHasOpposite SourceAudit.BeforeIn
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem coverChainPruned_rule (i : Fin 4) (v : Fin 39) (present : v∈coverChainRows i) :
    (v.val/13=i.val ∨ v.val%13=0) ↔ ¬ ∃ j : Fin 4, j < i ∧ ∃ u : Fin 39,
      Before coverChainRows i v u ∧ Before coverChainPrunedRows j u v := by
  have checked : ∀ (i : Fin 4) (v : Fin 39),
      v∈coverChainRows i → ((v.val/13=i.val ∨ v.val%13=0) ↔ ¬coverChainHasOpposite i v) := by decide
  refine (checked i v present).trans (not_congr ?_)
  constructor
  · rintro ⟨j,u,earlier,forward,backward⟩
    exact ⟨j,earlier,u,forward,backward⟩
  · rintro ⟨j,earlier,u,forward,backward⟩
    exact ⟨j,u,earlier,forward,backward⟩

/-- Opposite pruning keeps the forward block and the least vertex of
the preceding block wherever they exist. -/
theorem coverChainRows_pruned_eq : removeOppositeIntersections coverChainRows=coverChainPrunedRows := by
  classical
  funext i
  have equality (n : ℕ) (j : Fin 4) (rank : j.val=n) :
      removeOppositeIntersections coverChainRows j=coverChainPrunedRows j := by
    induction n using Nat.strong_induction_on generalizing j with
    | h n ih =>
      rw [removeOppositeIntersections]
      unfold coverChainPrunedRows
      apply List.filter_congr
      intro v inside
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [coverChainPruned_rule j v inside]
      apply not_congr
      constructor
      · rintro ⟨a,u,forward,backward⟩
        have earlier : a.val.val<n := rank ▸ (show a.val.val<j.val from a.property)
        rw [ih _ earlier a.val rfl] at backward
        exact ⟨a.val,a.property,u,forward,backward⟩
      · rintro ⟨a,earlier,u,forward,backward⟩
        have above : a.val<n := rank ▸ (show a.val<j.val from earlier)
        change u∈coverChainPrunedRows a ∧ v∈coverChainPrunedRows a ∧
          (coverChainPrunedRows a).idxOf u<(coverChainPrunedRows a).idxOf v at backward
        rw [← ih _ above a rfl] at backward
        exact ⟨⟨a,earlier⟩,u,forward,backward⟩
  exact equality i.val i rfl

/-- The three vertices occurring in two pruned rows. -/
def coverChainDouble : Finset (Fin 39) := {0,13,26}

/-- The pruned mass is 42. Each row holds at most 14 incidences, and
only the three first vertices can have degree two. -/
theorem coverChainRows_pruned_counts :
    let paths := removeOppositeIntersections coverChainRows
    (∑ i, (paths i).length)=42 ∧ (∀ i, (paths i).length≤14) ∧
      ∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤1+(if v∈coverChainDouble then 1 else 0) := by
  rw [coverChainRows_pruned_eq]
  exact ⟨by decide,by decide,by decide⟩

/-- Even with no mixed triangle conflicts, no erasure can pass the
three displayed original-average cover budget tests on these rows. -/
theorem coverChainRows_no_triangle_cover_budget (deleted : Finset (Fin 4 × Fin 39)) :
    let M := ∑ i, (coverChainRows i).length
    let paths := removeOppositeIntersections coverChainRows
    let K := ∑ i, (paths i).length
    let C := (pieceIncidences paths univ ∩ deleted).card
    let kept := erasePieceIncidences paths deleted
    ¬ (13*M+24*C≤24*K ∨
      ((2*(nonemptyTriangleRepairRows kept).card≤4 ∨ 2*(activeListVertices kept).card≤39) ∧ 5*M+12*C≤12*K)) := by
  let paths := removeOppositeIntersections coverChainRows
  let C := (pieceIncidences paths univ ∩ deleted).card
  let kept := erasePieceIncidences paths deleted
  let A := activeListVertices kept
  let B := nonemptyTriangleRepairRows kept
  let keptMass := ∑ i, (kept i).length
  have sub (i : Fin 4) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have simple (i : Fin 4) : (paths i).Nodup :=
    (removeOppositeIntersections_sublist coverChainRows i).nodup (coverChainRows_counts.2.1 i).2
  obtain ⟨mass,length,degree⟩ := coverChainRows_pruned_counts
  have accounted : keptMass+C=42 := (erasePieceIncidences_mass_add_loss simple univ deleted).trans mass
  have rowBound : keptMass≤14*B.card := calc
    _ = ∑ i ∈ B, (kept i).length := by
      symm
      apply sum_subset (subset_univ B)
      intro i _ absent
      have empty : kept i=[] := by
        by_contra some
        exact absent (mem_filter.mpr ⟨mem_univ _,some⟩)
      simp [empty]
    _ ≤ ∑ i ∈ B, 14 := sum_le_sum (fun i _ => (sub i).length_le.trans (length i))
    _ = _ := by simp [Nat.mul_comm]
  let marks := fun i => (kept i).toFinset
  have inside {i : Fin 4} {v : Fin 39} (h : v∈marks i) : v∈A :=
    mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have outside (v : Fin 39) (h : v∉A) : (occurrences marks v).card=0 := by
    apply card_eq_zero.mpr
    ext i
    simp only [mem_occurrences,Finset.notMem_empty,iff_false]
    exact fun on => h (inside on)
  have massAtVertices : keptMass=∑ v ∈ A, (occurrences marks v).card := calc
    _ = ∑ i, (marks i).card := sum_congr rfl fun i _ => (List.toFinset_card_of_nodup ((sub i).nodup (simple i))).symm
    _ = ∑ v, (occurrences marks v).card := (sum_occurrences marks).symm
    _ = _ := (sum_subset (subset_univ A) (fun v _ absent => outside v absent)).symm
  have keptDegree (v : Fin 39) : (occurrences marks v).card≤1+(if v∈coverChainDouble then 1 else 0) := by
    apply (card_le_card ?_).trans (degree v)
    intro i h
    have present : v∈marks i := (mem_occurrences (marks := marks)).mp h
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp present)))
  have vertexBound : keptMass≤A.card+3 := calc
    _ = ∑ v ∈ A, (occurrences marks v).card := massAtVertices
    _ ≤ ∑ v ∈ A, (1+(if v∈coverChainDouble then 1 else 0)) := sum_le_sum (fun v _ => keptDegree v)
    _ = A.card+(A∩coverChainDouble).card := by
      rw [sum_add_distrib,← card_filter]
      have equal : A.filter (fun v => v∈coverChainDouble)=A∩coverChainDouble := by
        ext v
        simp
      simp [equal]
    _ ≤ _ := Nat.add_le_add_left (by exact (card_le_card inter_subset_right).trans (by decide)) _
  let M := ∑ i, (coverChainRows i).length
  let K := ∑ i, (paths i).length
  change ¬ (13*M+24*C≤24*K ∨ ((2*B.card≤4 ∨ 2*A.card≤39) ∧ 5*M+12*C≤12*K))
  have initial : M=78 := coverChainRows_counts.2.2
  have pruned : K=42 := mass
  rw [initial,pruned]
  rintro (paid | ⟨sparse,paid⟩)
  · omega
  · rcases sparse with rows | vertices <;> omega

/-- The empty erasure is a triangle cover, and the separate low-mass
cleaning theorem still supplies a witness with the original caps. -/
theorem coverChainRows_empty_cover_and_witness :
    FullThreeTriangleIncidenceCover (removeOppositeIntersections coverChainRows) ∅ ∧
      (∃ v≤39, ∃ p≤4, ∃ rows : Fin p → List (Fin v),
        (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
          78≤8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤78 ∧ frozenListCaps 39 4 78 rows) := by
  have simple (i : Fin 4) := (coverChainRows_counts.2.1 i).2
  have admissible := coverChainRows_fullFree 6
  have mass := coverChainRows_counts.2.2
  constructor
  · intro b _ _ _ _
    exact ((removeOppositeIntersections_fullFree simple admissible) (by decide : 1+2≤6)).false b
  · have dense : 39≤∑ i, (coverChainRows i).length := by omega
    have long : 4≤∑ i, (coverChainRows i).length := by omega
    have low : (∑ i, (coverChainRows i).length)≤8*max 39 4 := by omega
    obtain ⟨v,fitV,p,fitP,rows,rowsSimple,full,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass coverChainRows simple admissible.halfFree (by decide)
        (by decide) (by decide) dense long low
    rw [mass] at lower upper caps
    exact ⟨v,fitV,p,fitP,rows,rowsSimple,full.halfFree,lower,upper,caps⟩

end OnlineReachabilityPreservers.SourceAudit
