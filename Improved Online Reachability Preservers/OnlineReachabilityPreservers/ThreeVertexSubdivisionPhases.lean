import OnlineReachabilityPreservers.MixedComponentPhaseSelection

/-! Phase masks across a three-vertex subdivision of one edge. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Replace the edge uv by a four-edge path through three new vertices. -/
def subdivideEdgeByThree (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 3) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u))
    | .inl x, .inr i => (x=u ∧ i=0) ∨ (x=v ∧ i=2)
    | .inr i, .inl x => (x=u ∧ i=0) ∨ (x=v ∧ i=2)
    | .inr i, .inr j => (i=1 ∧ j≠1) ∨ (j=1 ∧ i≠1)
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, fun both => h.2 (both.elim
        (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩))⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact h.1.ne rfl
    · exact h.elim (fun one => one.2 one.1) (fun one => one.2 one.1)⟩

/-- New selected vertices for the three possible nonempty
endpoint patterns of the original edge. -/
noncomputable def subdivisionMask (u v : V) (mask : Finset V) : Finset (V ⊕ Fin 3) :=
  mask.image Sum.inl ∪ ((univ : Finset (Fin 3)).filter
    (fun i => (i=0 ∧ v ∈ mask) ∨ (i=1 ∧ ¬(u ∈ mask ∧ v ∈ mask)) ∨ (i=2 ∧ u ∈ mask))).image Sum.inr

@[simp] theorem inl_mem_subdivisionMask (u v x : V) (mask : Finset V) :
    Sum.inl x ∈ subdivisionMask u v mask ↔ x ∈ mask := by
  simp [subdivisionMask]

@[simp] theorem inr_mem_subdivisionMask (u v : V) (i : Fin 3) (mask : Finset V) :
    Sum.inr i ∈ subdivisionMask u v mask ↔
      (i=0 ∧ v ∈ mask) ∨ (i=1 ∧ ¬(u ∈ mask ∧ v ∈ mask)) ∨ (i=2 ∧ u ∈ mask) := by
  simp [subdivisionMask]

/-- At least one old endpoint is present, and the mask adds exactly
two new vertices. -/
theorem subdivisionMask_card {u v : V} {mask : Finset V} (cover : u ∈ mask ∨ v ∈ mask) :
    (subdivisionMask u v mask).card = mask.card+2 := by
  let extra := (univ : Finset (Fin 3)).filter
    (fun i => (i=0 ∧ v ∈ mask) ∨ (i=1 ∧ ¬(u ∈ mask ∧ v ∈ mask)) ∨ (i=2 ∧ u ∈ mask))
  have disjoint : Disjoint (mask.image (Sum.inl : V → V ⊕ Fin 3)) (extra.image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro i onLeft onRight
    obtain ⟨x,_,rfl⟩ := mem_image.mp onLeft
    simp at onRight
  have extraCard : extra.card = 2 := by
    by_cases left : u ∈ mask <;> by_cases right : v ∈ mask
    · have shape : extra = {0,2} := by ext i; fin_cases i <;> simp [extra,left,right]
      rw [shape]
      decide
    · have shape : extra = {1,2} := by ext i; fin_cases i <;> simp [extra,left,right]
      rw [shape]
      decide
    · have shape : extra = {0,1} := by ext i; fin_cases i <;> simp [extra,left,right]
      rw [shape]
      decide
    · exact (cover.elim left right).elim
  change (mask.image Sum.inl ∪ extra.image Sum.inr).card = _
  rw [card_union_of_disjoint disjoint,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,extraCard]

/-- Subdivision keeps the degree-one condition for every mask. -/
theorem subdivisionMask_degreeOne {u v : V} (uv : G.Adj u v) {mask : Finset V}
    (safe : HasAtMostOneNeighbor G.Adj mask) :
    HasAtMostOneNeighbor (subdivideEdgeByThree G u v).Adj (subdivisionMask u v mask) := by
  let H := subdivideEdgeByThree G u v
  let kept := subdivisionMask u v mask
  have inlOn {x : V} : Sum.inl x ∈ kept ↔ x ∈ mask := inl_mem_subdivisionMask _ _ _ _
  have inrOn {i : Fin 3} : Sum.inr i ∈ kept ↔
      (i=0 ∧ v ∈ mask) ∨ (i=1 ∧ ¬(u ∈ mask ∧ v ∈ mask)) ∨ (i=2 ∧ u ∈ mask) :=
    inr_mem_subdivisionMask _ _ _ _
  have cross {x : V} {i : Fin 3} (h : H.Adj (Sum.inl x) (Sum.inr i)) :
      (x=u ∧ i=0) ∨ (x=v ∧ i=2) := h
  have adjacentOld {x y : V} (h : H.Adj (Sum.inl x) (Sum.inl y)) :
      G.Adj x y ∧ ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u)) := h
  have incompatible {x y : V} {i : Fin 3} (hx : x ∈ mask) (hy : y ∈ mask)
      (hi : Sum.inr i ∈ kept) (xy : H.Adj (Sum.inl x) (Sum.inl y))
      (xi : H.Adj (Sum.inl x) (Sum.inr i)) : False := by
    rcases cross xi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have vOn : v ∈ mask := by simpa using inrOn.mp hi
      have same := safe hx hy vOn (Or.inl (adjacentOld xy).1) (Or.inl uv)
      exact (adjacentOld xy).2 (Or.inl ⟨rfl,same⟩)
    · have uOn : u ∈ mask := by simpa using inrOn.mp hi
      have same := safe hx hy uOn (Or.inl (adjacentOld xy).1) (Or.inl uv.symm)
      exact (adjacentOld xy).2 (Or.inr ⟨rfl,same⟩)
  intro x y z onX onY onZ xy xz
  have xy' := xy.elim id SimpleGraph.Adj.symm
  have xz' := xz.elim id SimpleGraph.Adj.symm
  change x ∈ kept at onX
  change y ∈ kept at onY
  change z ∈ kept at onZ
  change H.Adj x y at xy'
  change H.Adj x z at xz'
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      cases z with
      | inl z => exact congrArg Sum.inl (safe (inlOn.mp onX) (inlOn.mp onY) (inlOn.mp onZ)
          (Or.inl (adjacentOld xy').1) (Or.inl (adjacentOld xz').1))
      | inr j => exact (incompatible (inlOn.mp onX) (inlOn.mp onY) onZ xy' xz').elim
    | inr i =>
      cases z with
      | inl z => exact (incompatible (inlOn.mp onX) (inlOn.mp onZ) onY xz' xy').elim
      | inr j =>
        rcases cross xy' with ⟨xU,rfl⟩ | ⟨xV,rfl⟩ <;> rcases cross xz' with ⟨xU',rfl⟩ | ⟨xV',rfl⟩
        · rfl
        · exact (uv.ne (xU.symm.trans xV')).elim
        · exact (uv.ne (xU'.symm.trans xV)).elim
        · rfl
  | inr i =>
    have oldAndNew {x : V} {j : Fin 3} (xOn : x ∈ mask) (jOn : Sum.inr j ∈ kept)
        (ix : H.Adj (Sum.inr i) (Sum.inl x)) (ij : H.Adj (Sum.inr i) (Sum.inr j)) : False := by
      rcases cross ix.symm with ⟨atU,first⟩ | ⟨atV,last⟩
      · subst x
        subst i
        have vOn : v ∈ mask := by simpa using inrOn.mp onX
        have j1 : j=1 := by
          change (0 = (1 : Fin 3) ∧ j≠1) ∨ (j=1 ∧ (0 : Fin 3)≠1) at ij
          simpa using ij
        subst j
        have notBoth : ¬(u ∈ mask ∧ v ∈ mask) := by simpa using inrOn.mp jOn
        exact notBoth ⟨xOn,vOn⟩
      · subst x
        subst i
        have uOn : u ∈ mask := by simpa using inrOn.mp onX
        have j1 : j=1 := by
          change (2 = (1 : Fin 3) ∧ j≠1) ∨ (j=1 ∧ (2 : Fin 3)≠1) at ij
          simpa using ij
        subst j
        have notBoth : ¬(u ∈ mask ∧ v ∈ mask) := by simpa using inrOn.mp jOn
        exact notBoth ⟨uOn,xOn⟩
    cases y with
    | inl y =>
      cases z with
      | inl z =>
        rcases cross xy'.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · have r := cross xz'.symm
          simp at r
          exact congrArg Sum.inl r.symm
        · have r := cross xz'.symm
          simp at r
          exact congrArg Sum.inl r.symm
      | inr j => exact (oldAndNew (inlOn.mp onY) onZ xy' xz').elim
    | inr j =>
      cases z with
      | inl z => exact (oldAndNew (inlOn.mp onZ) onY xz' xy').elim
      | inr k =>
        change (i=1 ∧ j≠1) ∨ (j=1 ∧ i≠1) at xy'
        change (i=1 ∧ k≠1) ∨ (k=1 ∧ i≠1) at xz'
        by_cases middle : i=1
        · subst i
          have jNot : j≠1 := by simpa using xy'
          have kNot : k≠1 := by simpa using xz'
          have ends (q : Fin 3) (notMiddle : q ≠ 1) : q=0 ∨ q=2 := by
            have range := q.isLt
            have notOne : q.val ≠ 1 := fun eq => notMiddle (Fin.ext eq)
            rcases (show q.val=0 ∨ q.val=2 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          have notBoth : ¬(u ∈ mask ∧ v ∈ mask) := by simpa using inrOn.mp onX
          rcases ends j jNot with jZero | jTwo <;> rcases ends k kNot with kZero | kTwo
          · exact congrArg Sum.inr (jZero.trans kZero.symm)
          · subst j
            subst k
            exact (notBoth ⟨by simpa using inrOn.mp onZ,by simpa using inrOn.mp onY⟩).elim
          · subst j
            subst k
            exact (notBoth ⟨by simpa using inrOn.mp onY,by simpa using inrOn.mp onZ⟩).elim
          · exact congrArg Sum.inr (jTwo.trans kTwo.symm)
        · have jOne : j=1 := (xy'.resolve_left (fun h => middle h.1)).1
          have kOne : k=1 := (xz'.resolve_left (fun h => middle h.1)).1
          exact congrArg Sum.inr (jOne.trans kOne.symm)

/-- The five positions on the replacement path. -/
def subdivisionPathVertex (u v : V) (i : Fin 5) : V ⊕ Fin 3 :=
  ![Sum.inl u,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inl v] i

/-- The four consecutive pairs of path positions are graph edges. -/
theorem subdivisionPathVertex_adj (u v : V) (i : Fin 4) :
    (subdivideEdgeByThree G u v).Adj
      (subdivisionPathVertex u v i.castSucc) (subdivisionPathVertex u v i.succ) := by
  fin_cases i <;> simp [subdivideEdgeByThree,subdivisionPathVertex]

/-- An old edge other than the subdivided edge is present unchanged. -/
theorem subdivideEdgeByThree_old_adj {u v x y : V} (h : G.Adj x y)
    (other : ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u))) :
    (subdivideEdgeByThree G u v).Adj (Sum.inl x) (Sum.inl y) := ⟨h,other⟩

/-- The three nonempty patterns for the two endpoints of an edge. -/
def retainedEdgePattern (left right : Prop) (pattern : Fin 3) : Prop :=
  if pattern=0 then left ∧ ¬right
  else if pattern=1 then ¬left ∧ right
  else left ∧ right

/-- Which old pattern gives a specified pattern on a new edge. -/
def precedingSubdivisionPattern (edge : Fin 4) (pattern : Fin 3) : Fin 3 :=
  if edge=1 then pattern-1 else if edge=2 then pattern+1 else pattern

/-- At least one endpoint of every new edge is retained. -/
theorem subdivisionMask_covers_path_edges {u v : V} {mask : Finset V}
    (covered : u ∈ mask ∨ v ∈ mask) (edge : Fin 4) :
    subdivisionPathVertex u v edge.castSucc ∈ subdivisionMask u v mask ∨
      subdivisionPathVertex u v edge.succ ∈ subdivisionMask u v mask := by
  fin_cases edge <;> by_cases left : u ∈ mask <;> by_cases right : v ∈ mask <;>
    simp [subdivisionPathVertex,left,right] at covered ⊢

/-- Each edge of the replacement path permutes the three nonempty
occupancy patterns of the edge it replaces. -/
theorem subdivisionMask_path_edge_pattern {u v : V} {mask : Finset V}
    (covered : u ∈ mask ∨ v ∈ mask) (edge : Fin 4) (pattern : Fin 3) :
    retainedEdgePattern
      (subdivisionPathVertex u v edge.castSucc ∈ subdivisionMask u v mask)
      (subdivisionPathVertex u v edge.succ ∈ subdivisionMask u v mask) pattern ↔
    retainedEdgePattern (u ∈ mask) (v ∈ mask) (precedingSubdivisionPattern edge pattern) := by
  fin_cases edge <;> fin_cases pattern <;> by_cases left : u ∈ mask <;> by_cases right : v ∈ mask <;>
    simp [subdivisionPathVertex,retainedEdgePattern,precedingSubdivisionPattern,left,right] at covered ⊢
  all_goals decide

/-- Uniform phase counts for the nonempty occupancy patterns are
preserved under the subdivision, up to the stated permutation. -/
theorem subdivisionMask_path_edge_pattern_count {u v : V} {k : ℕ} (mask : Fin k → Finset V)
    (covered : ∀ a, u ∈ mask a ∨ v ∈ mask a) (edge : Fin 4) (pattern : Fin 3) :
    ((univ : Finset (Fin k)).filter (fun a => retainedEdgePattern
      (subdivisionPathVertex u v edge.castSucc ∈ subdivisionMask u v (mask a))
      (subdivisionPathVertex u v edge.succ ∈ subdivisionMask u v (mask a)) pattern)).card =
    ((univ : Finset (Fin k)).filter (fun a => retainedEdgePattern (u ∈ mask a) (v ∈ mask a)
        (precedingSubdivisionPattern edge pattern))).card := by
  congr 1
  ext a
  simp only [mem_filter,mem_univ,true_and]
  exact subdivisionMask_path_edge_pattern (covered a) edge pattern

/-- All old vertices keep their membership, so the occupancy
counts on any unchanged edge are unchanged. -/
theorem subdivisionMask_old_edge_pattern_count (u v x y : V) {k : ℕ}
    (mask : Fin k → Finset V) (pattern : Fin 3) :
    ((univ : Finset (Fin k)).filter (fun a => retainedEdgePattern
      (Sum.inl x ∈ subdivisionMask u v (mask a))
      (Sum.inl y ∈ subdivisionMask u v (mask a)) pattern)).card =
    ((univ : Finset (Fin k)).filter
      (fun a => retainedEdgePattern (x ∈ mask a) (y ∈ mask a) pattern)).card := by
  simp only [inl_mem_subdivisionMask]

/-- The three pattern bounds on the replaced edge transfer to every
edge of the replacement path, allowing the construction to repeat. -/
theorem subdivisionMask_path_edge_is_balanced {u v : V} {k : ℕ}
    (mask : Fin k → Finset V) (covered : ∀ a, u ∈ mask a ∨ v ∈ mask a)
    (balanced : ∀ pattern : Fin 3,
      7*((univ : Finset (Fin k)).filter
        (fun a => retainedEdgePattern (u ∈ mask a) (v ∈ mask a) pattern)).card ≤ 3*k)
    (edge : Fin 4) :
    (∀ a, subdivisionPathVertex u v edge.castSucc ∈ subdivisionMask u v (mask a) ∨
      subdivisionPathVertex u v edge.succ ∈ subdivisionMask u v (mask a)) ∧
    (∀ pattern : Fin 3,
      7*((univ : Finset (Fin k)).filter (fun a => retainedEdgePattern
        (subdivisionPathVertex u v edge.castSucc ∈ subdivisionMask u v (mask a))
        (subdivisionPathVertex u v edge.succ ∈ subdivisionMask u v (mask a)) pattern)).card ≤ 3*k) := by
  refine ⟨fun a => subdivisionMask_covers_path_edges (covered a) edge,fun pattern => ?_⟩
  rw [subdivisionMask_path_edge_pattern_count mask covered edge pattern]
  exact balanced _

/-- If the replaced edge has bounded counts for its three nonempty
patterns, the subdivision preserves the three-sevenths bound on
every edge of the new graph. -/
theorem subdivisionMask_preserves_edge_probability {u v : V} {k : ℕ}
    (mask : Fin k → Finset V) (covered : ∀ a, u ∈ mask a ∨ v ∈ mask a)
    (balanced : ∀ state : Fin 3,
      7*((univ : Finset (Fin k)).filter
        (fun a => retainedEdgePattern (u ∈ mask a) (v ∈ mask a) state)).card ≤ 3*k)
    (oldBound : ∀ {x y}, G.Adj x y →
      7*((univ : Finset (Fin k)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*k)
    {x y : V ⊕ Fin 3} (edge : (subdivideEdgeByThree G u v).Adj x y) :
      7*((univ : Finset (Fin k)).filter
        (fun a => x ∈ subdivisionMask u v (mask a) ∧ y ∈ subdivisionMask u v (mask a))).card ≤ 3*k := by
  let kept (a : Fin k) := subdivisionMask u v (mask a)
  have pathBound (i : Fin 4) :
      7*((univ : Finset (Fin k)).filter
        (fun a => subdivisionPathVertex u v i.castSucc ∈ kept a ∧
          subdivisionPathVertex u v i.succ ∈ kept a)).card ≤ 3*k := by
    have count := subdivisionMask_path_edge_pattern_count mask covered i 2
    simp only [retainedEdgePattern,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,ite_false] at count
    change 7*((univ : Finset (Fin k)).filter (fun a =>
      subdivisionPathVertex u v i.castSucc ∈ subdivisionMask u v (mask a) ∧
      subdivisionPathVertex u v i.succ ∈ subdivisionMask u v (mask a))).card ≤ 3*k
    rw [count]
    exact balanced _
  have reverseBound (i : Fin 4) :
      7*((univ : Finset (Fin k)).filter
        (fun a => subdivisionPathVertex u v i.succ ∈ kept a ∧
          subdivisionPathVertex u v i.castSucc ∈ kept a)).card ≤ 3*k := by
    simpa only [and_comm] using pathBound i
  have mixed {a : V} {j : Fin 3}
      (adj : (subdivideEdgeByThree G u v).Adj (Sum.inl a) (Sum.inr j)) :
      7*((univ : Finset (Fin k)).filter
        (fun p => Sum.inl a ∈ kept p ∧ Sum.inr j ∈ kept p)).card ≤ 3*k := by
    change (a=u ∧ j=0) ∨ (a=v ∧ j=2) at adj
    rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pathBound 0
    · exact reverseBound 3
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change G.Adj x y ∧ _ at edge
      simpa only [inl_mem_subdivisionMask] using oldBound edge.1
    | inr y => exact mixed edge
  | inr x =>
    cases y with
    | inl y => simpa only [and_comm] using mixed edge.symm
    | inr y =>
      change (x=1 ∧ y≠1) ∨ (y=1 ∧ x≠1) at edge
      fin_cases x <;> fin_cases y
      all_goals first
        | exact pathBound 1
        | exact pathBound 2
        | exact reverseBound 1
        | exact reverseBound 2
        | exact ((show ¬ _ by decide) edge).elim

/-- The two additional retained vertices per phase cover the mass of the
three inserted vertices at the three-fifths rate. -/
theorem subdivisionMask_preserves_phase_mass [Fintype V] {u v : V} {k : ℕ}
    (mask : Fin k → Finset V) (covered : ∀ a, u ∈ mask a ∨ v ∈ mask a)
    (oldMass : (3*k)*Fintype.card V ≤ 5*(∑ a, (mask a).card)) :
    (3*k)*Fintype.card (V ⊕ Fin 3) ≤ 5*(∑ a, (subdivisionMask u v (mask a)).card) := by
  have each (a : Fin k) := subdivisionMask_card (covered a)
  rw [Fintype.card_sum,Fintype.card_fin]
  simp only [each,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  calc
    _ = (3*k)*Fintype.card V + 9*k := by ring
    _ ≤ 5*(∑ a, (mask a).card) + 10*k := Nat.add_le_add oldMass (by omega)
    _ = _ := by ring

end OnlineReachabilityPreservers
