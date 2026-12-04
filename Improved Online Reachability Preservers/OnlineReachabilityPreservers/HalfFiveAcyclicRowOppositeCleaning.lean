import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.HalfFiveBranchingCleaning
import OnlineReachabilityPreservers.HalfFiveHybridOppositeCleaning
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Prod.Lex

/-! Repair local opposite partners using forests on the labels of each row. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- An acyclic graph has an induced maximum-degree-one restriction
retaining two thirds of any prescribed finite vertex set. -/
theorem exists_large_induced_degree_one_of_acyclic {V : Type*}
    [Fintype V] [LinearOrder V] {G : SimpleGraph V} (acyclic : G.IsAcyclic) (s : Finset V) :
    ∃ kept ⊆ s, HasAtMostOneNeighbor G.Adj kept ∧ 2*s.card ≤ 3*kept.card := by
  classical
  let component (x : V) := (univ : Finset V).filter (G.Reachable x)
  have nonempty (x : V) : (component x).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,.refl x⟩⟩
  let root (x : V) := (component x).min' (nonempty x)
  have rootReach (x : V) : G.Reachable (root x) x :=
    ((mem_filter.mp (min'_mem _ (nonempty x))).2).symm
  have sameRoot {x y} (edge : G.Adj x y) : root x = root y := by
    have same : component x = component y := by
      ext z
      simp only [component,mem_filter,mem_univ,true_and]
      exact ⟨edge.reachable.symm.trans,edge.reachable.trans⟩
    simp [root,same]
  let height (x : V) := G.dist (root x) x
  let asc x y := G.Adj x y ∧ height y < height x
  have directed {x y} (adj : G.Adj x y) : asc x y ∨ asc y x := by
    have different := acyclic.dist_ne_of_adj adj (rootReach x)
    have comparison : height x ≠ height y := by simpa [height,← sameRoot adj] using different
    exact (lt_or_gt_of_ne comparison).elim (fun h => Or.inr ⟨adj.symm,h⟩) (fun h => Or.inl ⟨adj,h⟩)
  have one {x y z} (xy : asc x y) (xz : asc x z) : y = z := by
    obtain ⟨path,pathOk,pathLength⟩ := (rootReach x).exists_path_of_dist
    have parent {u} (adj : asc x u) : u = path.penultimate := by
      have reach := (rootReach x).trans adj.1.reachable
      obtain ⟨other,otherOk,otherLength⟩ := reach.exists_path_of_dist
      have on : u ∈ path.support := by
        by_contra off
        have inside := acyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          otherOk pathOk adj.1.symm off
        have eq := acyclic.path_concat pathOk otherOk adj.1 inside
        have step : G.dist (root x) u = G.dist (root x) x+1 := by
          rw [← otherLength,eq,SimpleGraph.Walk.length_concat,pathLength]
        have closer := adj.2
        dsimp [height] at closer
        rw [← sameRoot adj.1,step] at closer
        omega
      exact acyclic.eq_penultimate_of_adj_end pathOk adj.1 on
    exact (parent xy).trans (parent xz).symm
  let key (x : V) : ℕᵒᵈ ×ₗ V := toLex (OrderDual.toDual (height x),x)
  have injective : Function.Injective key :=
    fun _ _ h => congrArg (fun z => (ofLex z).2) h
  let forward (a b : ℕᵒᵈ ×ₗ V) : Prop :=
    ∃ x y, key x = a ∧ key y = b ∧ asc x y
  have increases ⦃a b⦄ (h : forward a b) : a < b := by
    obtain ⟨x,y,rfl,rfl,xy⟩ := h
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl xy.2)
  have unique ⦃a b c⦄ (h : forward a b) (g : forward a c) : b = c := by
    obtain ⟨x,y,rfl,rfl,xy⟩ := h
    obtain ⟨u,v,eq,rfl,uv⟩ := g
    have same := injective eq
    subst u
    exact congrArg key (one xy uv)
  obtain ⟨codes,codeSub,codeSafe,size⟩ :=
    exists_large_set_at_most_one_neighbor_of_unique_successor forward
      (fun {_ _} h => increases h) (fun {_ _ _} a b => unique a b) (s.image key)
  let kept := s.filter (fun x => key x ∈ codes)
  have codeEq : kept.image key = codes := by
    ext code
    constructor
    · rintro h
      obtain ⟨x,on,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp on).2
    · intro on
      obtain ⟨x,original,rfl⟩ := mem_image.mp (codeSub on)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨original,on⟩,rfl⟩
  rw [card_image_of_injective _ injective, ← codeEq,card_image_of_injective _ injective] at size
  refine ⟨kept,filter_subset _ _,?_,size⟩
  have lift {x y} (edge : G.Adj x y) : forward (key x) (key y) ∨ forward (key y) (key x) :=
    (directed edge).imp (fun h => ⟨x,y,rfl,rfl,h⟩) (fun h => ⟨y,x,rfl,rfl,h⟩)
  intro x y z hx hy hz xy xz
  exact injective (codeSafe (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    (lift (xy.elim id SimpleGraph.Adj.symm)) (lift (xz.elim id SimpleGraph.Adj.symm)))

/-- On a single row, join endpoints of a comparison if another row
orders them oppositely. -/
def rowOppositeGraph {V : Type*} [DecidableEq V] {p : ℕ} (rows : Fin p → List V)
    (i : Fin p) : SimpleGraph V where
  Adj x y := ∃ j, (Before rows i x y ∧ Before rows j y x) ∨
    (Before rows j x y ∧ Before rows i y x)
  symm := by
    constructor
    intro x y h
    obtain ⟨j,left | right⟩ := h
    · exact ⟨j,Or.inr left.symm⟩
    · exact ⟨j,Or.inl right.symm⟩
  loopless := by
    constructor
    intro x
    rintro ⟨j,left | right⟩
    · exact (listBefore_ne left.1) rfl
    · exact (listBefore_ne right.2) rfl

/-- Edges not already handled by a protected opposite cohort. -/
def unmarkedRowOppositeGraph {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p)) (i : Fin p) : SimpleGraph V where
  Adj x y := (rowOppositeGraph rows i).Adj x y ∧ mate i x = none ∧ mate i y = none
  symm := by
    constructor
    intro _ _ h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    constructor
    intro x h
    exact (rowOppositeGraph rows i).loopless.irrefl x h.1

/-- A degree-one selection in each unmarked row graph gives local opposite
partners while keeping all marked incidences and the same mass fraction. -/
theorem exists_local_opposite_partner_sublists_of_row_dissociation {V : Type*}
    [Fintype V] [LinearOrder V] {p num den : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2)
    (mate : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (fraction : num ≤ den)
    (choices : ∀ i, let labels := (rows i).toFinset.filter (fun x => mate i x = none)
      ∃ selected ⊆ labels, HasAtMostOneNeighbor (unmarkedRowOppositeGraph rows mate i).Adj selected ∧
        num*labels.card ≤ den*selected.card) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → mate i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      num*(∑ i, (rows i).length) ≤ den*(∑ i, (kept i).length) := by
  classical
  let eligible (i : Fin p) := (rows i).toFinset.filter (fun x => mate i x = none)
  choose selected inside safe retain using choices
  let kept (i : Fin p) := (rows i).filter fun x => decide (x ∈ selected i ∨ mate i x ≠ none)
  have sub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have present {i x} : x ∈ kept i ↔ x ∈ rows i ∧ (x ∈ selected i ∨ mate i x ≠ none) := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
  have chosen {i x} (on : x ∈ kept i) (no : mate i x = none) : x ∈ selected i :=
    (present.mp on).2.resolve_right (fun off => off no)
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  refine ⟨kept,sub,fun _ _ on yes => present.mpr ⟨on,Or.inr yes⟩,?_,?_⟩
  · intro x i j k ij ik
    obtain ⟨y,yPart⟩ := ij
    obtain ⟨z,zPart⟩ := ik
    have kind {b c} (r : Before kept i x b ∧ Before kept c b x ∨
        Before kept c x b ∧ Before kept i b x) :
        (x ∈ selected i ∧ b ∈ selected i ∧ (unmarkedRowOppositeGraph rows mate i).Adj x b) ∨
          mate i x = some c := by
      rcases r with ⟨fwd,bwd⟩ | ⟨bwd,fwd⟩
      · have a := lift fwd
        have b := lift bwd
        rcases matched a b with ⟨noneX,noneY,_,_⟩ | ⟨markX,_,_,_⟩
        · exact Or.inl ⟨chosen fwd.1 noneX,chosen fwd.2.1 noneY,⟨c,Or.inl ⟨a,b⟩⟩,noneX,noneY⟩
        · exact Or.inr markX
      · have a := lift fwd
        have b := lift bwd
        rcases matched a b with ⟨noneY,noneX,_,_⟩ | ⟨_,markX,_,_⟩
        · exact Or.inl ⟨chosen fwd.2.1 noneX,chosen fwd.1 noneY,⟨c,Or.inr ⟨b,a⟩⟩,noneX,noneY⟩
        · exact Or.inr markX
    rcases kind yPart with ⟨a,b,c⟩ | pairedJ <;> rcases kind zPart with ⟨_,d,e⟩ | pairedK
    · have same := safe i a b d (Or.inl c) (Or.inl e)
      subst z
      by_contra distinct
      rcases yPart with ⟨fwdJ,bwdJ⟩ | ⟨bwdJ,fwdJ⟩ <;>
        rcases zPart with ⟨fwdK,bwdK⟩ | ⟨bwdK,fwdK⟩
      · exact no_parallel_list_steps free (by decide) distinct (lift bwdJ) (lift bwdK)
      · exact lt_asymm fwdJ.2.2 fwdK.2.2
      · exact lt_asymm fwdJ.2.2 fwdK.2.2
      · exact no_parallel_list_steps free (by decide) distinct (lift bwdJ) (lift bwdK)
    · simp [c.2.1] at pairedK
    · simp [e.2.1] at pairedJ
    · exact Option.some.inj (pairedJ.symm.trans pairedK)
  · have rowCount (i : Fin p) : num*(rows i).length ≤ den*(kept i).length := by
      let marked := (rows i).toFinset.filter (fun x => mate i x ≠ none)
      have original : (eligible i).card + marked.card = (rows i).length := by
        rw [← List.toFinset_card_of_nodup (simple i)]
        exact card_filter_add_card_filter_not (fun x => mate i x = none)
      have exactKept : (kept i).toFinset = selected i ∪ marked := by
        ext x
        simp only [List.mem_toFinset, present,mem_union, marked,mem_filter]
        constructor
        · rintro ⟨on,pick | tag⟩
          · exact Or.inl pick
          · exact Or.inr ⟨on,tag⟩
        · rintro (pick | ⟨on,tag⟩)
          · exact ⟨List.mem_toFinset.mp (mem_filter.mp (inside i pick)).1,Or.inl pick⟩
          · exact ⟨on,Or.inr tag⟩
      have different : Disjoint (selected i) marked := disjoint_left.mpr fun x on also =>
        (mem_filter.mp also).2 (mem_filter.mp (inside i on)).2
      rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),exactKept,
        card_union_of_disjoint different]
      have count := retain i
      change num*(eligible i).card ≤ den*(selected i).card at count
      simpa only [← Nat.mul_add,original] using
        Nat.add_le_add count (Nat.mul_le_mul_right marked.card fraction)
    simp only [mul_sum]
    exact sum_le_sum (fun i _ => rowCount i)

/-- Keep every marked incidence, and repair the unmarked incidences by
selecting at least two thirds in each row's acyclic residual graph. -/
theorem exists_local_opposite_partner_sublists_of_marked_acyclic_row_graphs {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2)
    (mate : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (acyclic : ∀ i, (unmarkedRowOppositeGraph rows mate i).IsAcyclic) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → mate i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      2*(∑ i, (rows i).length) ≤ 3*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_row_dissociation rows simple free mate matched
    (by decide) (fun i => exists_large_induced_degree_one_of_acyclic (acyclic i) _)

@[simp] private theorem unmarkedRowOppositeGraph_all_none {V : Type*} [DecidableEq V]
    {p : ℕ} (rows : Fin p → List V) (i : Fin p) :
    unmarkedRowOppositeGraph rows (fun _ _ => none) i = rowOppositeGraph rows i := by
  ext x y
  simp [unmarkedRowOppositeGraph]

/-- The unmarked specialization repairs any family whose row opposite
graphs are acyclic. -/
theorem exists_local_opposite_partner_sublists_of_acyclic_row_graphs {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2)
    (acyclic : ∀ i, (rowOppositeGraph rows i).IsAcyclic) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      2*(∑ i, (rows i).length) ≤ 3*(∑ i, (kept i).length) := by
  obtain ⟨kept,sub,_,unique,mass⟩ :=
    exists_local_opposite_partner_sublists_of_marked_acyclic_row_graphs rows simple free
      (fun _ _ => none) (by intro i j x y _ _; exact Or.inl ⟨rfl,rfl,rfl,rfl⟩)
      (fun i => by simpa using acyclic i)
  exact ⟨kept,sub,unique,mass⟩

/-- Degree-one selections retaining three fifths of the unmarked row
labels suffice for the original half-five regularity caps. -/
theorem regularization_list_frozen_half_five_of_marked_row_dissociation {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (choices : ∀ i, let labels := (rows i).toFinset.filter (fun x => mate i x = none)
      ∃ selected ⊆ labels, HasAtMostOneNeighbor (unmarkedRowOppositeGraph rows mate i).Adj selected ∧
        3*labels.card ≤ 5*selected.card)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok b _ => (allowed ok).false b,by omega,upper,caps⟩
  · obtain ⟨kept,sub,_,unique,large⟩ := exists_local_opposite_partner_sublists_of_row_dissociation
      rows simple (fun k ok => free (by omega)) mate matched (by decide) choices
    have upper : (∑ i, (kept i).length) ≤ M :=
      sum_le_sum (fun i _ => (sub i).length_le)
    have denseVertices : 8*n ≤ M := by
      exact (Nat.mul_le_mul_left 8 (le_max_left n p)).trans (by omega)
    have denseRows : 8*p ≤ M := by
      exact (Nat.mul_le_mul_left 8 (le_max_right n p)).trans (by omega)
    exact regularization_list_frozen_half_five_of_dense_local_partner_mass kept
      (fun i => (sub i).nodup (simple i))
      (localOrderAdmissible_of_sublist (half := true) (k := 5) simple sub free)
      unique hn hp denseVertices denseRows large upper

/-- Acyclic residual row graphs suffice for frozen cleaning in the
presence of marked opposite cohorts. -/
theorem regularization_list_frozen_half_five_of_marked_acyclic_row_graphs {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (acyclic : ∀ i, (unmarkedRowOppositeGraph rows mate i).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_marked_row_dissociation rows simple free
    mate matched _ hn hp dense long
  intro i
  let labels := (rows i).toFinset.filter (fun x => mate i x = none)
  obtain ⟨selected,sub,safe,count⟩ :=
    exists_large_induced_degree_one_of_acyclic (acyclic i) labels
  exact ⟨selected,sub,safe,show 3*labels.card ≤ 5*selected.card by omega⟩

/-- Acyclicity of each row's opposite graph suffices for frozen half-five
cleaning, even with branching in the opposite graph of rows at a vertex. -/
theorem regularization_list_frozen_half_five_of_acyclic_row_graphs {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (acyclic : ∀ i, (rowOppositeGraph rows i).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_marked_acyclic_row_graphs rows simple free
    (fun _ _ => none) (by intro i j x y _ _; exact Or.inl ⟨rfl,rfl,rfl,rfl⟩)
    (fun i => by simpa using acyclic i) hn hp dense long

/-- The marked-forest cleaning theorem for literal distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_marked_acyclic_row_graphs {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (acyclic : ∀ i, (unmarkedRowOppositeGraph rows mate i).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_marked_acyclic_row_graphs
        rows (fun i => (valid i).2) free mate matched acyclic hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- A small preliminary deletion can make the unmarked row graphs acyclic.
Keeping two thirds of what remains then pays the original-width fits. -/
theorem regularization_list_frozen_half_five_of_acyclic_after_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (removed : Finset (Fin p × Fin n))
    (mate : Fin p → Fin n → Option (Fin p))
    (matched : MarkedOppositeCohorts (erasePieceIncidences rows removed) mate)
    (acyclic : ∀ i, (unmarkedRowOppositeGraph (erasePieceIncidences rows removed) mate i).IsAcyclic)
    (few : 10*(pieceIncidences rows univ ∩ removed).card ≤ ∑ i, (rows i).length)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ ok b _ => (allowed ok).false b,by omega,upper,caps⟩
  · let erased := erasePieceIncidences rows removed
    let sub := erasePieceIncidences_sublist rows removed
    have erasedSimple (i) := (sub i).nodup (simple i)
    have erasedFree : HalfBridgeFree (Before erased) 2 :=
      localOrderAdmissible_of_sublist (half := true) (k := 2) simple sub
        (fun k ok => free (by omega))
    obtain ⟨kept,keptSub,_,unique,large⟩ := exists_local_opposite_partner_sublists_of_marked_acyclic_row_graphs
      erased erasedSimple erasedFree mate matched acyclic
    have accounting := erasePieceIncidences_mass_add_loss simple univ removed
    change (∑ i, (erased i).length) + (pieceIncidences rows univ ∩ removed).card = M at accounting
    have keptOriginal (i) := (keptSub i).trans (sub i)
    have upper : (∑ i, (kept i).length) ≤ M :=
      sum_le_sum (fun i _ => (keptOriginal i).length_le)
    have denseVertices : 8*n ≤ M :=
      (Nat.mul_le_mul_left 8 (le_max_left n p)).trans (by omega)
    have denseRows : 8*p ≤ M :=
      (Nat.mul_le_mul_left 8 (le_max_right n p)).trans (by omega)
    exact regularization_list_frozen_half_five_of_dense_local_partner_mass kept
      (fun i => (keptOriginal i).nodup (simple i))
      (localOrderAdmissible_of_sublist (half := true) (k := 5) simple keptOriginal free)
      unique hn hp denseVertices denseRows (by omega) upper


/-- Mark the reciprocal cohorts on the retained rows and test the residual
forests, without requiring a supplied marking. -/
theorem regularization_list_frozen_half_five_of_reciprocal_forests_after_erasure {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (removed : Finset (Fin p × Fin n))
    (acyclic : let kept := erasePieceIncidences rows removed
      ∀ i, (unmarkedRowOppositeGraph kept (markReciprocalOppositeCohorts kept) i).IsAcyclic)
    (few : 10*(pieceIncidences rows univ ∩ removed).card ≤ ∑ i, (rows i).length)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_acyclic_after_erasure rows simple free removed _
    (markedOppositeCohorts_markReciprocalOppositeCohorts _) acyclic few hn hp dense long

/-- On fixed rows, automatic reciprocal marking leaves a subgraph of
the residual row graph of any compatible marking. -/
theorem unmarkedRowOppositeGraph_reciprocal_le {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (matched : MarkedOppositeCohorts rows mate) (i : Fin p) :
    unmarkedRowOppositeGraph rows (markReciprocalOppositeCohorts rows) i ≤
      unmarkedRowOppositeGraph rows mate i := by
  classical
  intro x y h
  obtain ⟨edge,autoX,autoY⟩ := h
  obtain ⟨j,reverse | reverse⟩ := edge
  · rcases matched reverse.1 reverse.2 with ⟨noX,noY,_,_⟩ | ⟨markX,_,_,_⟩
    · exact ⟨⟨j,Or.inl reverse⟩,noX,noY⟩
    · have reciprocal := matched.reciprocal_of_marked reverse.1 reverse.2 markX
      have hasMate : ∃ k, ReciprocalOppositeCohort rows i k x := ⟨j,reciprocal⟩
      simp [markReciprocalOppositeCohorts,hasMate] at autoX
  · rcases matched reverse.2 reverse.1 with ⟨noY,noX,_,_⟩ | ⟨markY,_,_,_⟩
    · exact ⟨⟨j,Or.inr reverse⟩,noX,noY⟩
    · have reciprocal := matched.reciprocal_of_marked reverse.2 reverse.1 markY
      have hasMate : ∃ k, ReciprocalOppositeCohort rows i k y := ⟨j,reciprocal⟩
      simp [markReciprocalOppositeCohorts,hasMate] at autoY

/-- There exists a compatible marking with acyclic residual row graphs
exactly when the automatic reciprocal marking has that property. -/
theorem exists_acyclic_residual_marking_iff_reciprocal {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (rows : Fin p → List V) :
    (∃ mate, MarkedOppositeCohorts rows mate ∧
      ∀ i, (unmarkedRowOppositeGraph rows mate i).IsAcyclic) ↔
    ∀ i, (unmarkedRowOppositeGraph rows (markReciprocalOppositeCohorts rows) i).IsAcyclic := by
  constructor
  · rintro ⟨mate,matched,forest⟩ i
    exact (forest i).anti (unmarkedRowOppositeGraph_reciprocal_le rows mate matched i)
  · intro forest
    exact ⟨_,markedOppositeCohorts_markReciprocalOppositeCohorts rows,forest⟩

end OnlineReachabilityPreservers
