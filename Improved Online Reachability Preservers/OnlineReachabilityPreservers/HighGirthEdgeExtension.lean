import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace OnlineReachabilityPreservers

open SimpleGraph Finset

private theorem walk_split_at_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (walk : G.Walk a b) (member : s(u,v) ∈ walk.edges) :
    (∃ initial : G.Walk a u, ∃ adjacent : G.Adj u v, ∃ final : G.Walk v b,
      walk = initial.append (.cons adjacent final)) ∨
    (∃ initial : G.Walk a v, ∃ adjacent : G.Adj v u, ∃ final : G.Walk u b,
      walk = initial.append (.cons adjacent final)) := by
  induction walk with
  | nil => simp at member
  | @cons a x b step tail ih =>
    rw [Walk.edges_cons,List.mem_cons] at member
    rcases member with edge | later
    · rcases Sym2.eq_iff.mp edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨.nil,step,tail,rfl⟩
      · exact Or.inr ⟨.nil,step,tail,rfl⟩
    · rcases ih later with ⟨initial,adjacent,final,split⟩ | ⟨initial,adjacent,final,split⟩
      · exact Or.inl ⟨.cons step initial,adjacent,final,by rw [split]; rfl⟩
      · exact Or.inr ⟨.cons step initial,adjacent,final,by rw [split]; rfl⟩

private theorem walk_around_split_edge {V : Type*} {G : SimpleGraph V} {u v a : V}
    {walk : G.Walk a a} (trail : walk.IsTrail) {initial : G.Walk a u}
    {adjacent : G.Adj u v} {final : G.Walk v a} (split : walk = initial.append (.cons adjacent final)) :
    ∃ remaining : G.Walk v u, s(u,v) ∉ remaining.edges ∧ remaining.length+1 = walk.length := by
  have unique : (initial.edges ++ s(u,v) :: final.edges).Nodup := by
    simpa only [split,Walk.edges_append,Walk.edges_cons] using trail.edges_nodup
  have initialAvoids : s(u,v) ∉ initial.edges := fun occurrence =>
    (List.disjoint_of_nodup_append unique) occurrence (by simp)
  have finalAvoids : s(u,v) ∉ final.edges :=
    (List.nodup_cons.mp (unique.sublist (List.sublist_append_right _ _))).1
  refine ⟨final.append initial,?_,?_⟩
  · simpa only [Walk.edges_append,List.mem_append,not_or] using And.intro finalAvoids initialAvoids
  · rw [split,Walk.length_append,Walk.length_append,Walk.length_cons]
    omega

private theorem cycle_without_edge {V : Type*} {G : SimpleGraph V} {u v a : V}
    {walk : G.Walk a a} (cycle : walk.IsCycle) (member : s(u,v) ∈ walk.edges) :
    ∃ remaining : G.Walk u v, s(u,v) ∉ remaining.edges ∧ remaining.length+1 = walk.length := by
  rcases walk_split_at_edge walk member with ⟨_,_,_,split⟩ | ⟨_,_,_,split⟩
  · obtain ⟨remaining,avoids,length⟩ := walk_around_split_edge cycle.isTrail split
    exact ⟨remaining.reverse,by simpa only [Walk.edges_reverse,List.mem_reverse] using avoids,
      by simpa only [Walk.length_reverse] using length⟩
  · obtain ⟨remaining,avoids,length⟩ := walk_around_split_edge cycle.isTrail split
    exact ⟨remaining,by simpa only [Sym2.eq_swap] using avoids,length⟩

/-- Adding one edge maintains a girth lower bound when its endpoints have
no existing walk short enough to form a cycle below that bound. -/
theorem egirth_add_edge_of_walk_lengths {V : Type*} {G : SimpleGraph V} {u v : V} {radius : ℕ}
    (current : (radius:ℕ∞) ≤ G.egirth) (separated : ∀ walk : G.Walk u v, radius ≤ walk.length+1) :
    (radius:ℕ∞) ≤ (G ⊔ SimpleGraph.edge u v).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a walk cycle
  let H := G ⊔ SimpleGraph.edge u v
  have originalEdges {x y : V} (w : H.Walk x y) (avoids : s(u,v) ∉ w.edges) :
      ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e member
    have inUnion := w.edges_subset_edgeSet member
    change e ∈ (G ⊔ SimpleGraph.edge u v).edgeSet at inUnion
    rw [SimpleGraph.edgeSet_sup] at inUnion
    rcases inUnion with original | new
    · exact original
    have equal := Set.mem_singleton_iff.mp (SimpleGraph.edgeSet_edge_subset new)
    exact (avoids (equal ▸ member)).elim
  by_cases contains : s(u,v) ∈ walk.edges
  · obtain ⟨remaining,avoids,length⟩ := cycle_without_edge cycle contains
    have enough := separated (remaining.transfer G (originalEdges remaining avoids))
    rw [Walk.length_transfer,length] at enough
    exact_mod_cast enough
  · let original := walk.transfer G (originalEdges walk contains)
    have originalCycle : original.IsCycle := by
      refine ⟨⟨⟨by simpa only [original,Walk.edges_transfer] using cycle.edges_nodup⟩,?_⟩,
        by simpa only [original,Walk.support_transfer] using cycle.support_nodup⟩
      intro nil
      have enough := cycle.three_le_length
      have zero : original.length = 0 := by simp [nil]
      rw [show original.length = walk.length from walk.length_transfer _] at zero
      omega
    have enough := current.trans originalCycle.egirth_le_length
    simpa only [original,Walk.length_transfer] using enough

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices reachable from `start` by a walk of at most the given length. -/
def shortWalkBall (start : V) : ℕ → Finset V
  | 0 => {start}
  | radius+1 => (shortWalkBall start radius).biUnion fun v => insert v (G.neighborFinset v)

theorem mem_shortWalkBall {start target : V} {radius : ℕ} :
    target ∈ shortWalkBall G start radius ↔ ∃ walk : G.Walk start target, walk.length ≤ radius := by
  induction radius generalizing target with
  | zero =>
    constructor
    · intro member
      have equal : target = start := Finset.mem_singleton.mp member
      subst target
      exact ⟨.nil,by simp⟩
    · rintro ⟨walk,length⟩
      cases walk with
      | nil => simp [shortWalkBall]
      | cons h tail => simp at length
  | succ radius ih =>
    constructor
    · intro member
      obtain ⟨v,near,neighbor⟩ := Finset.mem_biUnion.mp member
      obtain ⟨walk,length⟩ := ih.mp near
      rcases Finset.mem_insert.mp neighbor with rfl | adjacent
      · exact ⟨walk,length.trans (Nat.le_succ _)⟩
      · exact ⟨walk.concat ((G.mem_neighborFinset v target).mp adjacent),by simpa using length⟩
    · rintro ⟨walk,length⟩
      generalize revDef : walk.reverse = reverse
      cases reverse with
      | nil =>
        exact Finset.mem_biUnion.mpr ⟨start,ih.mpr ⟨.nil,by simp⟩,Finset.mem_insert_self _ _⟩
      | @cons target middle start adjacent tail =>
        have short : tail.reverse.length ≤ radius := by
          rw [← Walk.length_reverse walk,revDef,Walk.length_cons] at length
          simpa only [Walk.length_reverse,Nat.add_le_add_iff_right] using length
        exact Finset.mem_biUnion.mpr ⟨middle,ih.mpr ⟨tail.reverse,short⟩,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset middle target).mpr adjacent.symm)⟩

/-- A finite graph of maximum degree `D` has at most `(D+1)^radius`
vertices in each closed walk ball. -/
theorem card_shortWalkBall_le {D : ℕ} (degreeBound : ∀ v, G.degree v ≤ D) (start : V) (radius : ℕ) :
    (shortWalkBall G start radius).card ≤ (D+1)^radius := by
  induction radius with
  | zero => simp [shortWalkBall]
  | succ radius ih =>
    change ((shortWalkBall G start radius).biUnion fun v => insert v (G.neighborFinset v)).card ≤ (D+1)^(radius+1)
    calc
      _ ≤ (shortWalkBall G start radius).card * (D+1) := by
        apply Finset.card_biUnion_le_card_mul
        intro v _
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (degreeBound v) 1
      _ ≤ (D+1)^radius * (D+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

end OnlineReachabilityPreservers
