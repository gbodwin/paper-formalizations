import GreedyShortcuts.ChainCoverFlowPaths

/-! Every disjoint family defines a feasible competitor of exactly the
negative of its coverage cost. The extractor is not used in this direction. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments ChainUnion ChainCover Finset SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {cap value : ℕ}

namespace Flow

noncomputable def totalCost (f : Flow G cap value) : ℤ :=
  ∑ x,∑ y,(f.amount x y : ℤ)*cost x y

def IsMinCost (f : Flow G cap value) : Prop :=
  ∀ g : Flow G cap value, f.totalCost ≤ g.totalCost

theorem totalCost_eq_neg_marked (f : Flow G cap value) : f.totalCost = -(f.marked.card : ℤ) := by
  classical
  let e : V ↪ Vertex V := ⟨Vertex.entry,fun _ _ h => (Vertex.part.inj h).1⟩
  let row (x : Vertex V) := ∑ y,(f.amount x y : ℤ)*cost x y
  have hrow (v : V) : row (e v) = -(f.amount (Vertex.entry v) (Vertex.mark v) : ℤ) := by
    change (∑ y,(f.amount (Vertex.entry v) y : ℤ)*cost (Vertex.entry v) y) = _
    rw [Finset.sum_eq_single (Vertex.mark v)]
    · have hmark : markInput (Vertex.entry v) (Vertex.mark v) := ⟨v,rfl,rfl⟩
      simp [cost,hmark]
    · intro y _ hne
      have hm : ¬ markInput (Vertex.entry v) y := by
        rintro ⟨w,hw,rfl⟩
        exact hne (congrArg Vertex.mark ((Vertex.part.inj hw).1).symm)
      simp [cost,hm]
    · simp
  have houtside (x : Vertex V) (hx : x ∉ univ.map e) : row x = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    have hm : ¬ markInput x y := by
      rintro ⟨v,rfl,rfl⟩
      exact hx (Finset.mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    simp [cost,hm]
  have hsum : (∑ v,f.amount (Vertex.entry v) (Vertex.mark v)) = f.marked.card := by
    calc
      _ = ∑ v, if v ∈ f.marked then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        have hb := f.bounded (Vertex.entry v) (Vertex.mark v)
        rw [capacity_into_mark] at hb
        by_cases hv : v ∈ f.marked
        · rw [ite_eq_left hv]
          exact le_antisymm hb ((f.mem_marked v).mp hv)
        · rw [ite_eq_right hv]
          exact Nat.eq_zero_of_not_pos (fun h => hv ((f.mem_marked v).mpr h))
      _ = f.marked.card := by simp [marked]
  change (∑ x,row x) = _
  calc
    _ = ∑ x ∈ univ.map e,row x := (Finset.sum_subset (subset_univ _) (fun x _ hx => houtside x hx)).symm
    _ = ∑ v,row (e v) := Finset.sum_map _ _ _
    _ = -((∑ v,f.amount (Vertex.entry v) (Vertex.mark v) : ℕ) : ℤ) := by
      simp only [hrow,Finset.sum_neg_distrib,Nat.cast_sum]
    _ = _ := by rw [hsum]

end Flow

private theorem traverse_mark_through (p : DWalk (.source : Vertex V) .sink)
    (hp : Allowed (edge G) p) (v : V) :
    traverse p (Vertex.mark v) (Vertex.exit v) = traverse p (Vertex.entry v) (Vertex.mark v) := by
  have hb := traverse_balance p (Vertex.mark v)
  simp only [Vertex.mark,reduceCtorEq,ite_false,add_zero] at hb
  change (∑ y,traverse p (Vertex.mark v) y) = ∑ x,traverse p x (Vertex.mark v) at hb
  have ho : (∑ y,traverse p (Vertex.mark v) y) = traverse p (Vertex.mark v) (Vertex.exit v) := by
    apply Finset.sum_eq_single (Vertex.exit v)
    · intro y _ hn
      exact Nat.eq_zero_of_not_pos (fun he => hn ((edge_out_of_mark G y v).mp (traverse_pos_edge hp he)))
    · simp
  have hi : (∑ x,traverse p x (Vertex.mark v)) = traverse p (Vertex.entry v) (Vertex.mark v) := by
    apply Finset.sum_eq_single (Vertex.entry v)
    · intro x _ hn
      exact Nat.eq_zero_of_not_pos (fun he => hn ((edge_into_mark G x v).mp (traverse_pos_edge hp he)))
    · simp
  rwa [ho,hi] at hb

theorem exists_flow_of_disjoint_chains (hG : Acyclic G) {k : ℕ} (C : Fin k → Chain G)
    (hdisj : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    ∃ f : Flow G k k, f.marked = coveredVertices C := by
  classical
  choose P hP hmark using (fun i => chain_unit_path (C i))
  have hp (i : Fin k) : (P i).IsPath :=
    ChainDistance.Context.allowed_isPath (split_acyclic hG) (P i) (hP i)
  have hcount (i : Fin k) (v : V) :
      traverse (P i) (Vertex.entry v) (Vertex.mark v) = if v ∈ (C i).support then 1 else 0 := by
    have h := traverse_le_one (hp i) (Vertex.entry v) (Vertex.mark v)
    by_cases hv : v ∈ (C i).support
    · rw [ite_eq_left hv]
      exact le_antisymm h ((hmark i v).mpr hv)
    · rw [ite_eq_right hv]
      exact Nat.eq_zero_of_not_pos (fun hpos => hv ((hmark i v).mp hpos))
  let xval (x y : Vertex V) := ∑ i,traverse (P i) x y
  have hsum (v : V) : xval (Vertex.entry v) (Vertex.mark v) =
      if v ∈ coveredVertices C then 1 else 0 := by
    by_cases hc : v ∈ coveredVertices C
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
      rw [ite_eq_left hc]
      unfold xval
      rw [Finset.sum_eq_single i]
      · simp [hcount,hi]
      · intro j _ hj
        have hnj : v ∉ (C j).support := fun hv =>
          Finset.disjoint_left.mp (hdisj hj) hv hi
        simp [hcount,hnj]
      · simp
    · rw [ite_eq_right hc]
      apply Finset.sum_eq_zero
      intro i _
      have hn : v ∉ (C i).support := fun hi => hc (Finset.mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      simp [hcount,hn]
  have hunit (v : V) : xval (Vertex.entry v) (Vertex.mark v) ≤ 1 := by
    rw [hsum]
    split <;> omega
  let f : Flow G k k := {
    amount := xval
    bounded := by
      intro x y
      by_cases he : edge G x y
      · by_cases hm : markInput x y ∨ markOutput x y
        · rcases hm with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
          · simpa only [capacity_into_mark] using hunit v
          · simp only [capacity_out_of_mark,xval,traverse_mark_through _ (hP _)]
            exact hunit v
        · rw [capacity,ite_eq_left he,ite_eq_right hm]
          calc
            _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum (fun i _ => traverse_le_one (hp i) x y)
            _ = k := by simp
      · rw [capacity,ite_eq_right he]
        apply Nat.le_of_eq
        apply Finset.sum_eq_zero
        intro i _
        exact Nat.eq_zero_of_not_pos (fun hpos => he (traverse_pos_edge (hP i) hpos))
    balance := by
      intro x
      have add_units (y : Vertex V) :
          (if x=y then k else 0) = ∑ _i : Fin k, (if x=y then 1 else 0) := by
        split_ifs <;> simp
      simp only [xval,add_units,Finset.sum_comm (s := (univ : Finset (Vertex V))),
        ←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => traverse_balance (P i) x)
  }
  refine ⟨f,?_⟩
  ext v
  rw [f.mem_marked,Flow.supportEdge,show f.amount (Vertex.entry v) (Vertex.mark v) = _ from hsum v]
  by_cases hv : v ∈ coveredVertices C <;> simp [hv]

end GreedyShortcuts.ChainCoverFlow
