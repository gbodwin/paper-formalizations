import OnlineReachabilityPreservers.WindowArcVolume
import OnlineReachabilityPreservers.LastArcResidual

/-! Count direct labels at a single rank, allowing any available return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical
variable {d : ℕ}

/-- The window uses ranks in the source, before taking sublists. -/
def CrossesRank (src rows : Family n p) (i : Fin p) (y : Fin n) (q : ℕ) :=
  ∃ m, Window src rows i y m ∧ (src i).idxOf m < q ∧ q ≤ (src i).idxOf y

noncomputable def markedBy (src rows : Family n p) (i : Fin p) (S : Finset ℕ) :=
  (rows i).toFinset.filter fun y => ∃ q ∈ S, CrossesRank src rows i y q

variable (base : Support src rows 6)
include base in
/-- A direct path pays at most once at each chosen rank. A different
reserved return may be used for every occurrence and rank. -/
theorem one_rank (q : ℕ) :
    ∑ y ∈ markedBy src rows i {q}, (directs src rows W i y).card ≤
      (earlierLinks src rows i q).card := by
  let f := directs src rows W i
  let S := markedBy src rows i {q}
  have data (y) (hy : y ∈ S) : CrossesRank src rows i y q := by
    obtain ⟨q',inQ,hit⟩ := (mem_filter.mp hy).2
    rwa [mem_singleton.mp inQ] at hit
  have apart : (S : Set (Fin n)).PairwiseDisjoint f := by
    intro y hy u hu ne
    refine disjoint_left.mpr ?_
    intro a ay au
    obtain ⟨m,left,lo,hi⟩ := data y hy
    obtain ⟨t,right,l,h⟩ := data u hu
    obtain ⟨j,x,z,s⟩ := (mem_filter.mp ay).2
    obtain ⟨c,w,v,r⟩ := (mem_filter.mp au).2
    exact ne (recover base s r left right
      ⟨left.back.1,right.back.2.1,lo.trans_le h⟩
      ⟨right.back.1,left.back.2.1,l.trans_le hi⟩).2.1
  rw [← card_biUnion apart]
  apply card_le_card
  intro a ha
  obtain ⟨y,hy,on⟩ := mem_biUnion.mp ha
  obtain ⟨m,win,lo,_⟩ := data y hy
  obtain ⟨j,x,z,s⟩ := (mem_filter.mp on).2
  exact mem_filter.mpr ⟨mem_univ _,s.1.1.ai,x,s.1.1.first.1,s.1.1.direct.1,
    (landing_after base s win).2.2.trans lo⟩

theorem covered_of_directs (le : (directs src rows W i y).card ≤ d) :
    Covered src rows W d Prod.fst i y := by
  refine ⟨directs src rows W i y,?_,le,?_⟩
  · intro on
    obtain ⟨j,x,z,s⟩ := (mem_filter.mp on).2
    exact s.1.1.ai rfl
  intro j a x z s
  exact .inr (.inr (.inr (.inl (mem_filter.mpr ⟨mem_univ _,j,x,z,s⟩))))

include base in
theorem one_rank_uncovered (q : ℕ) :
    (d+1) * ((markedBy src rows i {q}).filter fun y =>
      ¬ Covered src rows W d Prod.fst i y).card ≤ (earlierLinks src rows i q).card := by
  let S := markedBy src rows i {q}
  let A := S.filter fun y => ¬ Covered src rows W d Prod.fst i y
  calc
    _ = ∑ _y ∈ A, (d+1) := by rw [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
    _ ≤ ∑ y ∈ A, (directs src rows W i y).card := sum_le_sum fun y hy =>
      Nat.succ_le_of_lt (lt_of_not_ge fun h => (mem_filter.mp hy).2 (covered_of_directs h))
    _ ≤ ∑ y ∈ S, (directs src rows W i y).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := one_rank base q

end OnlineReachabilityPreservers.LastArc
