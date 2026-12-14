import OnlineReachabilityPreservers.FjordPieces

/-! Three classes of incidences, each legal as a separate block family.
Within the crossing class the two choices have complementary sizes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

def Selection (rows : Fin p → List (Fin n)) (W K : ℕ) : Prop :=
  ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧
    BridgeFree (Before (marked rows W T)) 8 ∧ (∑ i, (T i).card) = K ∧
    ∀ i, ∀ x ∈ T i, Crossing rows W i x

theorem partition (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8) (W : ℕ) :
    ∃ K, tally rows W = overlap rows W + K ∧
      Selection rows W (overlap rows W) ∧ Selection rows W K := by
  classical
  let S (x) := (column rows W x).filter fun i => ¬ Landing rows W x i
  refine ⟨∑ x, (S x).card,?_,?_,?_⟩
  · unfold overlap tally
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (card_filter_add_card_filter_not ..).symm
  · let T (i : Fin p) := univ.filter fun x => i ∈ both rows W x
    have mem (i x) (h : x ∈ T i) : i ∈ column rows W x ∧ Landing rows W x i :=
      mem_filter.mp (mem_filter.mp h).2
    refine ⟨T,fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1,
      split ss meet safe free ?_,?_,fun i x h => (mem_column.mp (mem i x h).1).2⟩
    · intro j s t st
      exact ⟨(mem_column.mp (mem _ _ (mem_marked.mp st.2.1).2.2).1).2,
        (mem _ _ (mem_marked.mp st.1).2.2).2⟩
    simp only [T,card_filter]
    rw [sum_comm]
    simp [overlap]
  let T (i : Fin p) := univ.filter fun x => i ∈ S x
  have mem (i x) (h : x ∈ T i) : i ∈ column rows W x ∧ ¬Landing rows W x i :=
    mem_filter.mp (mem_filter.mp h).2
  have cross (i x) (h : x ∈ T i) := (mem_column.mp (mem i x h).1).2
  refine ⟨T,fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1,
    split_of_avoid_double ss (@meet) safe free (.inr ⟨cross,?_⟩),?_,cross⟩
  · exact fun i x h j e _ turn => (mem j x e).2 (turn.landing (mem i x h).1)
  simp only [T,card_filter]
  rw [sum_comm]
  simp

theorem third (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8) (W : ℕ) :
    ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧
      (∑ i, (rows i).length) ≤ 3*∑ i, (T i).card ∧ BridgeFree (Before (marked rows W T)) 8 := by
  obtain ⟨K,eq,⟨A,sa,fa,ca,_⟩,⟨B,sb,fb,cb,_⟩⟩ := partition ss meet safe free W
  obtain ⟨C,sc,off,ec⟩ := River.complement rows ss W
  by_cases a : (∑ i, (rows i).length) ≤ 3*∑ i, (A i).card
  · exact ⟨A,sa,a,fa⟩
  by_cases b : (∑ i, (rows i).length) ≤ 3*∑ i, (B i).card
  · exact ⟨B,sb,b,fb⟩
  exact ⟨C,sc,by omega,local_split ss (@meet) safe free (.inl off)⟩

end OnlineReachabilityPreservers.Fjord
