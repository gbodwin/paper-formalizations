import OnlineReachabilityPreservers.DegreeTwoDissociation
import OnlineReachabilityPreservers.HalfFiveAcyclicRowOppositeCleaning
import OnlineReachabilityPreservers.HalfFiveOppositeCycles
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Cyclic residual row graphs with maximum degree two. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

private theorem degreeTwo_other_neighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x a b c : V}
    (small : G.degree x ≤ 2) (ab : a ≠ b) (ac : a ≠ c)
    (edgeA : G.Adj x a) (edgeB : G.Adj x b) (edgeC : G.Adj x c) : b = c := by
  classical
  have subset : ({a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro z point
    rcases mem_insert.mp point with rfl | point
    · exact (G.mem_neighborFinset _ _).mpr edgeA
    · obtain rfl := mem_singleton.mp point
      exact (G.mem_neighborFinset _ _).mpr edgeB
  have fits : (G.neighborFinset x).card ≤ ({a,b} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree,card_pair ab]
    exact small
  have on := (G.mem_neighborFinset _ _).mpr edgeC
  rw [← eq_of_subset_of_card_le subset fits] at on
  exact ((mem_insert.mp on).resolve_left (fun eq => ac eq.symm) |> mem_singleton.mp).symm

/-- A side of a residual square must be a consecutive opposite link.
A third shared label between its endpoints would have to be both of the
other two square corners, by the degree bounds at the endpoints. -/
private theorem unmarkedRowOppositeGraph_square_side
    {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {rows : Fin p → List V} {mate : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows mate)
    {i : Fin p} [DecidableRel (unmarkedRowOppositeGraph rows mate i).Adj]
    {x y a b : V} (smallX : (unmarkedRowOppositeGraph rows mate i).degree x ≤ 2)
    (smallY : (unmarkedRowOppositeGraph rows mate i).degree y ≤ 2) (apartA : y ≠ a) (apartB : x ≠ b) (apart : a ≠ b)
    (xy : (unmarkedRowOppositeGraph rows mate i).Adj x y)
    (xa : (unmarkedRowOppositeGraph rows mate i).Adj x a)
    (yb : (unmarkedRowOppositeGraph rows mate i).Adj y b) :
    (oppositeLinkGraphOfHalfTwo rows free).Adj x y := by
  let G := unmarkedRowOppositeGraph rows mate i
  have side {u v c d : V} (smallU : G.degree u ≤ 2) (smallV : G.degree v ≤ 2) (vne : v ≠ c) (une : u ≠ d) (sep : c ≠ d)
      (edge : G.Adj u v) (left : G.Adj u c) (right : G.Adj v d)
      {j : Fin p} (forward : Before rows i u v) (backward : Before rows j v u) :
      OppositeNeighbors rows i j u v := by
    have rowNe : i ≠ j := by
      rintro rfl
      exact lt_asymm forward.2.2 backward.2.2
    refine ⟨rowNe,forward,backward,?_⟩
    rintro ⟨z,uz,zv,zOn⟩
    have zu : Before rows j z u := by
      rcases listBefore_total zOn backward.2.1 (listBefore_ne uz).symm with right | parallel
      · exact right
      · exact (no_parallel_list_steps free (by decide) rowNe uz parallel).elim
    have vz : Before rows j v z := by
      rcases listBefore_total backward.1 zOn (listBefore_ne zv).symm with right | parallel
      · exact right
      · exact (no_parallel_list_steps free (by decide) rowNe zv parallel).elim
    have noZ : mate i z = none := by
      rcases matched uz zu with ⟨_,noZ,_,_⟩ | ⟨yes,_,_,_⟩
      · exact noZ
      · have noU := edge.2.1
        rw [yes] at noU
        contradiction
    have uzIn : G.Adj u z := ⟨⟨j,Or.inl ⟨uz,zu⟩⟩,edge.2.1,noZ⟩
    have zvIn : G.Adj z v := ⟨⟨j,Or.inl ⟨zv,vz⟩⟩,noZ,edge.2.2⟩
    have eqC := degreeTwo_other_neighbor G smallU vne (listBefore_ne zv).symm edge left uzIn
    have eqD := degreeTwo_other_neighbor G smallV une (listBefore_ne uz) edge.symm right zvIn.symm
    exact sep (eqC.trans eqD.symm)
  obtain ⟨j,h | h⟩ := xy.1
  · exact ⟨i,j,side smallX smallY apartA apartB apart xy xa yb h.1 h.2⟩
  · exact ⟨j,i,oppositeNeighbors_swap_of_halfTwo free
      (side smallY smallX apartB apartA apart.symm xy.symm yb xa h.2 h.1)⟩

/-- A residual four-cycle whose vertices all have degree at most two
is excluded by half-four-freeness and compatible marks. -/
theorem unmarkedRowOppositeGraph_no_four_cycle_of_local_degree {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows mate) (i : Fin p)
    [DecidableRel (unmarkedRowOppositeGraph rows mate i).Adj]
    {x : V} (walk : (unmarkedRowOppositeGraph rows mate i).Walk x x) (cycle : walk.IsCycle)
    (small : ∀ v ∈ walk.support, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2) :
    walk.length ≠ 4 := by
  intro lengthFour
  let two : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  have different {a b : ℕ} (aIn : a < 4) (bIn : b < 4) (apart : a ≠ b) :
      walk.getVert a ≠ walk.getVert b := by
    intro eq
    exact apart (cycle.getVert_injOn' (show a ≤ walk.length-1 by omega)
      (show b ≤ walk.length-1 by omega) eq)
  have startEnd : walk.getVert 4 = walk.getVert 0 := by
    rw [← lengthFour,walk.getVert_length,walk.getVert_zero]
  have ab := walk.adj_getVert_succ (i := 0) (by omega)
  have bc := walk.adj_getVert_succ (i := 1) (by omega)
  have cd := walk.adj_getVert_succ (i := 2) (by omega)
  have da : (unmarkedRowOppositeGraph rows mate i).Adj (walk.getVert 3) (walk.getVert 0) :=
    startEnd ▸ walk.adj_getVert_succ (i := 3) (by omega)
  have ac := different (a := 0) (b := 2) (by decide) (by decide) (by decide)
  have bd := different (a := 1) (b := 3) (by decide) (by decide) (by decide)
  have localDegree (a : ℕ) := small (walk.getVert a) (walk.getVert_mem_support a)
  apply halfFour_oppositeLinkGraph_no_square free ac bd
  · exact unmarkedRowOppositeGraph_square_side two matched (localDegree 0) (localDegree 1) bd ac
      (different (by decide) (by decide) (by decide)) ab da.symm bc
  · exact unmarkedRowOppositeGraph_square_side two matched (localDegree 1) (localDegree 2) ac.symm bd
      (different (by decide) (by decide) (by decide)) bc ab.symm cd
  · exact unmarkedRowOppositeGraph_square_side two matched (localDegree 2) (localDegree 3) bd.symm ac.symm
      (different (by decide) (by decide) (by decide)) cd bc.symm da
  · exact unmarkedRowOppositeGraph_square_side two matched (localDegree 3) (localDegree 0) ac bd.symm
      (different (by decide) (by decide) (by decide)) da cd.symm ab


/-- No residual row graph of maximum degree two contains a four-cycle
in a half-four-free system with compatible marks. -/
theorem unmarkedRowOppositeGraph_no_four_cycle {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows mate) (i : Fin p)
    [DecidableRel (unmarkedRowOppositeGraph rows mate i).Adj]
    (small : ∀ v, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2)
    {x : V} (walk : (unmarkedRowOppositeGraph rows mate i).Walk x x) (cycle : walk.IsCycle) :
    walk.length ≠ 4 :=
  unmarkedRowOppositeGraph_no_four_cycle_of_local_degree rows mate free matched i walk cycle
    (fun v _ => small v)

open scoped Classical in
/-- Residual row graphs of maximum degree two permit frozen half-five
cleaning provided no residual component is a seven-cycle. Four-cycles
are already excluded by the half-bridge hypothesis. -/
theorem regularization_list_frozen_half_five_of_degree_two_rows_without_seven_cycles {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (degree : ∀ i v, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2)
    (noSeven : ∀ i ⦃v⦄ (walk : (unmarkedRowOppositeGraph rows mate i).Walk v v),
      walk.IsCycle → walk.length ≠ 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  apply regularization_list_frozen_half_five_of_marked_row_dissociation rows simple free
    mate matched _ hn hp dense long
  intro i
  have four : HalfBridgeFree (Before rows) 4 := fun _ bound => free (bound.trans (by decide))
  exact degreeTwo_exists_large_induced_degree_one_of_subset _ (degree i)
    (fun {_} walk cycle => ⟨unmarkedRowOppositeGraph_no_four_cycle rows mate four matched i
      (degree i) walk cycle,noSeven i walk cycle⟩) _

open scoped Classical in
/-- The degree-two row criterion for literal distinct nonempty systems. -/
theorem regularization_literal_frozen_half_five_of_degree_two_rows_without_seven_cycles {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (degree : ∀ i v, (unmarkedRowOppositeGraph rows mate i).degree v ≤ 2)
    (noSeven : ∀ i ⦃v⦄ (walk : (unmarkedRowOppositeGraph rows mate i).Walk v v),
      walk.IsCycle → walk.length ≠ 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_degree_two_rows_without_seven_cycles
        rows (fun i => (valid i).2) free mate matched degree (fun i {_} walk cycle =>
          noSeven i walk cycle) hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
