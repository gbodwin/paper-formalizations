import OnlineReachabilityPreservers.HalfSixFullThreeOppositeLinks

/-! Counting three-step paths in an opposite-link graph with girth at least seven. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V : Type*}

private theorem depthThree_paths_equal {G : SimpleGraph V}
    (longCycles : ∀ a (walk : G.Walk a a), walk.IsCycle → 6<walk.length)
    {a b : V} {p q : G.Walk a b} (left : p.IsPath) (right : q.IsPath) (short : p.length+q.length≤6) : p=q := by
  by_contra different
  obtain ⟨vertex,_,_,cycle,isCycle,bound⟩ := left.exists_isCycle_length_le_add_of_ne right different
  exact (longCycles vertex cycle isCycle).not_ge (bound.trans short)

private noncomputable def depthThree_choose {size : ℕ} {s : Finset V} (fits : size≤s.card) : Fin size ↪ ↥s :=
  (Fin.castLEEmb (show size≤Fintype.card ↥s by simpa only [Fintype.card_coe] using fits)).trans
    (Fintype.equivFin ↥s).symm.toEmbedding

/-- A nonempty graph with minimum degree at least `d` and no cycle through length six
has at least `d (d - 1)^2` vertices. -/
theorem simpleGraph_card_ge_depth_three [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (minimum : ∀ v, d≤G.degree v)
    (longCycles : ∀ v (walk : G.Walk v v), walk.IsCycle → 6<walk.length) :
    d*(d-1)^2≤Fintype.card V := by
  classical
  let root : V := Classical.choice ‹Nonempty V›
  let first : Fin d ↪ ↥(G.neighborFinset root) :=
    depthThree_choose (by simpa only [G.card_neighborFinset_eq_degree] using minimum root)
  let a (i : Fin d) := (first i).val
  have edgeA (i : Fin d) : G.Adj root (a i) := (G.mem_neighborFinset root (a i)).mp (first i).property
  let next (u prev : V) (back : G.Adj u prev) : Fin (d-1) ↪ ↥((G.neighborFinset u).erase prev) :=
    depthThree_choose (by
      rw [card_erase_of_mem ((G.mem_neighborFinset u prev).mpr back),G.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (minimum u) 1)
  let second (i : Fin d) := next (a i) root (edgeA i).symm
  let b (i : Fin d) (j : Fin (d-1)) := (second i j).val
  have secondMem (i : Fin d) (j : Fin (d-1)) : b i j≠root ∧ G.Adj (a i) (b i j) := by
    have both := mem_erase.mp (second i j).property
    exact ⟨both.1,(G.mem_neighborFinset (a i) (b i j)).mp both.2⟩
  let third (i : Fin d) (j : Fin (d-1)) := next (b i j) (a i) (secondMem i j).2.symm
  let c (i : Fin d) (j k : Fin (d-1)) := (third i j k).val
  have thirdMem (i : Fin d) (j k : Fin (d-1)) : c i j k≠a i ∧ G.Adj (b i j) (c i j k) := by
    have both := mem_erase.mp (third i j k).property
    exact ⟨both.1,(G.mem_neighborFinset (b i j) (c i j k)).mp both.2⟩
  have notRoot (i : Fin d) (j k : Fin (d-1)) : c i j k≠root := by
    intro same
    have triangle : G.Adj (b i j) root := same ▸ (thirdMem i j k).2
    let p : G.Walk root (b i j) := .cons (edgeA i) (.cons (secondMem i j).2 .nil)
    let q : G.Walk root (b i j) := .cons triangle.symm .nil
    have pPath : p.IsPath := by
      simp [p,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support,(edgeA i).ne,
        (secondMem i j).1.symm,(secondMem i j).2.ne]
    have qPath : q.IsPath := by
      simp [q,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support,triangle.ne.symm]
    have equal := depthThree_paths_equal longCycles pPath qPath (by change 2+1≤6; decide)
    have lengths := congrArg SimpleGraph.Walk.length equal
    change 2=1 at lengths
    omega
  have endpointInjective : Function.Injective (fun x : Fin d × Fin (d-1) × Fin (d-1) => c x.1 x.2.1 x.2.2) := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ same
    change c i j k=c i' j' k' at same
    let p : G.Walk root (c i j k) :=
      .cons (edgeA i) (.cons (secondMem i j).2 (.cons (thirdMem i j k).2 .nil))
    let q : G.Walk root (c i j k) :=
      .cons (edgeA i') (.cons (secondMem i' j').2 (.cons (same.symm ▸ (thirdMem i' j' k').2) .nil))
    have pPath : p.IsPath := by
      simp [p,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support,(edgeA i).ne,(secondMem i j).1.symm,
        (notRoot i j k).symm,(secondMem i j).2.ne,(thirdMem i j k).1.symm,(thirdMem i j k).2.ne]
    have qPath : q.IsPath := by
      simp [q,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support,same,(edgeA i').ne,(secondMem i' j').1.symm,
        (notRoot i' j' k').symm,(secondMem i' j').2.ne,(thirdMem i' j' k').1.symm,(thirdMem i' j' k').2.ne]
    have equal := depthThree_paths_equal longCycles pPath qPath (by change 3+3≤6; decide)
    have firstEq := congrArg (fun walk : G.Walk root (c i j k) => walk.getVert 1) equal
    have secondEq := congrArg (fun walk : G.Walk root (c i j k) => walk.getVert 2) equal
    change a i=a i' at firstEq
    change b i j=b i' j' at secondEq
    have iEq := first.injective (Subtype.ext firstEq)
    subst i'
    have jEq := (second i).injective (Subtype.ext secondEq)
    subst j'
    have kEq := (third i j).injective (Subtype.ext same)
    subst k'
    rfl
  have count := Fintype.card_le_of_injective _ endpointInjective
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using count

local notation "Before" => SourceAudit.BeforeIn

/-- The minimum-degree count applies to opposite links under half-six and full-three exclusion. -/
theorem halfSixFullThree_oppositeLinkGraph_min_degree [Fintype V] [Nonempty V] [DecidableEq V]
    {I : Type*} [LinearOrder I] {paths : I → List V} (three : BridgeFree (Before paths) 3)
    (six : HalfBridgeFree (Before paths) 6) (d : ℕ) [DecidableRel (oppositeLinkGraph paths three).Adj]
    (minimum : ∀ v, d≤(oppositeLinkGraph paths three).degree v) : d*(d-1)^2≤Fintype.card V :=
  simpleGraph_card_ge_depth_three (oppositeLinkGraph paths three) d minimum
    (fun _ cycle simple => halfSixFullThree_oppositeLinkGraph_cycle_length_gt_six three six cycle simple)

end OnlineReachabilityPreservers
