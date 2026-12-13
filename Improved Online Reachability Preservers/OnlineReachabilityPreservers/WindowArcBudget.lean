import OnlineReachabilityPreservers.WindowArcCount

/-! A bound for many selected ranks on each path, counting each start once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical
variable {d : ℕ}

theorem many_ranks (base : Support src rows 6) (Q : Finset ℕ) :
    (d+1) * ((markedBy src rows i Q).filter fun y =>
      ¬ Covered src rows W d Prod.fst i y).card ≤
    ∑ q ∈ Q, (earlierLinks src rows i q).card := by
  let f := fun q => (markedBy src rows i {q}).filter fun y =>
    ¬ Covered src rows W d Prod.fst i y
  have sub : ((markedBy src rows i Q).filter fun y =>
      ¬ Covered src rows W d Prod.fst i y) ⊆ Q.biUnion f := by
    intro y m
    obtain ⟨on,away⟩ := mem_filter.mp m
    obtain ⟨hit,q,inQ,cross⟩ := mem_filter.mp on
    exact mem_biUnion.mpr ⟨q,inQ,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hit,q,mem_singleton_self q,cross⟩,away⟩⟩
  refine (Nat.mul_le_mul_left (d+1) ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun q _ => one_rank_uncovered base q

noncomputable def touched (src rows : Family n p) (Q : Fin p → Finset ℕ) :=
  ∑ i, (markedBy src rows i (Q i)).card

noncomputable def rankCharge (src rows : Family n p) (Q : Fin p → Finset ℕ) :=
  ∑ i, ∑ q ∈ Q i, (earlierLinks src rows i q).card

/-- No witness triangles or colors enter the two quantities on the left.
A position whose interval contains several ranks is counted once. -/
theorem budget (base : Support src rows 6) (Q : Fin p → Finset ℕ) :
    (d+1) * touched src rows Q ≤
      rankCharge src rows Q + (d+1) * mass (pool src rows W d Prod.fst) := by
  unfold rankCharge touched mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  let good := fun y => Covered src rows W d Prod.fst i y
  let A := markedBy src rows i (Q i)
  have le : (A.filter good).card ≤ (pool src rows W d Prod.fst i).length := by
    refine (card_le_card ?_).trans (List.toFinset_card_le _)
    intro y m
    obtain ⟨hit,test⟩ := mem_filter.mp m
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (mem_filter.mp hit).1,decide_eq_true test⟩)
  rw [← card_filter_add_card_filter_not (s := A) good,Nat.mul_add,Nat.add_comm]
  exact Nat.add_le_add (many_ranks base _) (Nat.mul_le_mul_left _ le)

end OnlineReachabilityPreservers.LastArc
