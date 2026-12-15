import OnlineReachabilityPreservers.DeltaPacking
import OnlineReachabilityPreservers.HalfSixIntervalPairMatching

/-! Resolve every unprotected turn at full cutoff eight into a pair of
positions, one per block. The two sides have separate copies of a
position. A cover may safely merge copies before erasing positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Juniper
open Finset Delta River MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {S : Finset (Fin p)}

abbrev Pos (n p : ℕ) := Fin p × Fin n
abbrev Edges (n p : ℕ) := Finset (Pos n p × Pos n p)

def Resolves (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p))
    (E : Edges n p) : Prop :=
  ∀ ⦃i u x y v⦄, Turn rows W (fun j => (rows j).toFinset) i u x y v →
    ¬ Shield rows S i u v →
      ∃ a ∈ ({u,x} : Finset _), ∃ b ∈ ({y,v} : Finset _), ((i,a),(i,b)) ∈ E

theorem cut {E : Edges n p} (ss : ∀ i, (rows i).Nodup) (res : Resolves rows W S E) :
    ∃ D, BipartitePairMatching E D ∧
      ∃ U : Fin p → Finset (Fin n), (∀ i, U i ⊆ (rows i).toFinset) ∧ Ready rows W S U ∧
        (∑ i, (rows i).length) ≤ D.card + ∑ i, (U i).card := by
  classical
  obtain ⟨A,B,D,_,_,hits,matchD,count⟩ := exists_bipartite_pair_cover_and_matching E
  let U (i) := (rows i).toFinset.filter fun z => (i,z) ∉ A ∪ B
  have part (i) : U i ⊆ (rows i).toFinset := filter_subset ..
  refine ⟨D,matchD,U,part,?_,?_⟩
  · intro i u x y v t
    obtain ⟨mu,mx,my,mv⟩ := t.marked
    by_contra bad
    have old : Turn rows W (fun j => (rows j).toFinset) i u x y v :=
      {t with marked := ⟨part i mu,part i mx,part i my,part i mv⟩}
    obtain ⟨a,ha,b,hb,e⟩ := res old bad
    have h (z : Fin n) (hz : z ∈ U i) : (i,z) ∉ A ∪ B := (mem_filter.mp hz).2
    rcases hits _ e with l|r
    · exact h a ((show ({u,x} : Finset _) ⊆ U i by simp [insert_subset_iff,mu,mx]) ha) (mem_union_left _ l)
    exact h b ((show ({y,v} : Finset _) ⊆ U i by simp [insert_subset_iff,my,mv]) hb) (mem_union_right _ r)
  have cover : cells (fun i => (rows i).toFinset) ⊆ (A ∪ B) ∪ cells U := by
    rintro ⟨i,z⟩ h
    by_cases on : (i,z) ∈ A ∪ B
    · exact mem_union_left _ on
    exact mem_union_right _ (cell_mem.mpr (mem_filter.mpr ⟨cell_mem.mp h,on⟩))
  have cost := (card_union_le A B).trans_eq count
  have bound := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right cost _))
  simpa only [cell_count,List.toFinset_card_of_nodup (ss _)] using bound

end OnlineReachabilityPreservers.Juniper
