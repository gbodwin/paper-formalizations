import Inside
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace Better.Rooted
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

noncomputable def demands (s : V) : Arcs V := by
  classical exact ({s} : Finset V) ×ˢ (univ : Finset V)

@[simp] theorem demand (s x y : V) : (x,y) ∈ demands s ↔ x = s := by
  classical simp [demands,eq_comm]

def parent (π : Scheme G) (s x : V) := (π (s,x)).w.atV ((π (s,x)).n-1)

theorem prev (π : Scheme G) (h : Consistent π) (s x : V) (i : ℕ)
    (hi : i < (π (s,x)).n) :
    (π (s,x)).w.atV (i+1) ≠ s ∧
    (π (s,x)).w.atV i = parent π s ((π (s,x)).w.atV (i+1)) := by
  let p := π (s,x)
  let y := p.w.atV (i+1)
  let q := π (s,y)
  have fst : p.w.atV 0 = q.w.atV 0 := p.w.first.trans q.w.first.symm
  have last : p.w.atV (i+1) = q.w.atV q.n := q.w.last.symm
  constructor
  · intro e
    have impossible := p.w.inj (Subset.refl _) p.sh (i := i+1) (j := 0) hi (Nat.zero_le _)
      (e.trans p.w.first.symm)
    omega
  change p.w.atV i = q.w.atV (q.n-1)
  rcases h (s,x) (s,y) 0 (i+1) 0 q.n (by omega) hi (Nat.zero_le _) le_rfl fst last
    with ⟨_,eq,inter⟩ | ⟨neg,_⟩
  · have ix : q.n-1 = i := by omega
    rw [ix]
    by_cases z : i = 0
    · exact (congrArg p.w.atV z).trans (fst.trans (congrArg q.w.atV z.symm))
    simpa using inter i (by omega) (by omega)
  exact (Nat.not_lt_zero _ neg).elim

theorem small (π : Scheme G) (h : Consistent π) (s : V) :
    (overlay π (demands s)).ncard ≤ Fintype.card V - 1 := by
  classical
  let A := (univ : Finset V).erase s
  have sub : overlay π (demands s) ⊆ (fun x => s(parent π s x,x)) '' (A : Set V) := by
    rintro _ ⟨⟨z,x⟩,hp,i,hi,rfl⟩
    obtain rfl := (demand s z x).mp hp
    obtain ⟨ne,eq⟩ := prev π h z x i hi
    exact ⟨_,mem_erase.mpr ⟨ne,mem_univ _⟩,congrArg (fun v => s(v,_)) eq.symm⟩
  have le : (overlay π (demands s)).ncard ≤ A.card := by
    simpa using (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  simpa [A,card_erase_of_mem] using le

theorem source_overlay (π : Scheme G) (s : V) :
    ∃ H ≤ G, H.edgeSet = overlay π (demands s) ∧ H.Connected ∧
      ∀ y, H.edist s y = G.edist s y := by
  obtain ⟨H,eq,sub,serv⟩ := overlay_preserves π (demands s)
  have root (y : V) : H.edist s y = G.edist s y := serv (s,y) (by simp)
  have reach (y : V) : H.Reachable s y := by
    apply SimpleGraph.reachable_of_edist_ne_top
    rw [root]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (walk_bound (fun _ _ e => mem_arcs.mp e) (π (s,y)).w)
  exact ⟨H,sub,eq,(SimpleGraph.connected_iff H).mpr
    ⟨fun x y => (reach x).symm.trans (reach y),⟨s⟩⟩,root⟩

/-- A rooted distance-preserving tree is exactly an overlay that admits
a globally consistent choice. Unrelated preassigned routes need not agree. -/
theorem bfs_iff (conn : ∀ x y, G.Reachable x y) (s : V) :
    (H ≤ G ∧ H.IsTree ∧ ∀ y, H.edist s y = G.edist s y) ↔
      ∃ π : Scheme G, Consistent π ∧ H.edgeSet = overlay π (demands s) := by
  constructor
  · rintro ⟨le,tree,dist⟩
    have keep : ∀ p ∈ demands s, H.edist p.1 p.2 = G.edist p.1 p.2 := by
      rintro ⟨x,y⟩ hp
      have e := (demand _ _ _).mp hp
      subst x; exact dist y
    obtain ⟨π,c,sub⟩ := Noise.consistent_inside le conn (demands s) keep
    obtain ⟨J,_,eq,j,_⟩ := source_overlay π s
    have inc := SimpleGraph.edgeSet_subset_edgeSet.mp (eq.symm ▸ sub : J.edgeSet ⊆ H.edgeSet)
    have same : H = J := le_antisymm ((SimpleGraph.isTree_iff_minimal_connected.mp tree).2 j inc) inc
    exact ⟨π,c,by rw [same,eq]⟩
  rintro ⟨π,c,eq⟩
  obtain ⟨J,sub,je,j,dist⟩ := source_overlay π s
  have same := SimpleGraph.edgeSet_injective (je.trans eq.symm)
  subst J
  refine ⟨sub,SimpleGraph.isTree_iff_connected_and_card.mpr ⟨j,?_⟩,dist⟩
  apply le_antisymm _ j.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq,eq,Nat.card_eq_fintype_card]
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have := small π c s
  omega
end Better.Rooted
