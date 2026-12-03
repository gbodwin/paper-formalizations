import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.HighGirthProjectedTerminalRepair
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! A dense family for the additive projection bound. -/
namespace OnlineReachabilityPreservers

/-- A directed triangle cannot move between disjoint comparison tags. -/
theorem DirectedRowTriangle.owners_eq_of_comparison_tags {I V G : Type*} [DecidableEq V]
    {paths : I → List V} (c : DirectedRowTriangle paths) (owner : I → G) (tag : V → G)
    (respects : ∀ {i x y}, SourceAudit.BeforeIn paths i x y → tag x=owner i ∧ tag y=owner i) :
    ∀ i, owner (c.row i)=owner (c.row 0) := by
  have one : owner (c.row 1)=owner (c.row 0) :=
    (respects (c.step 1)).1.symm.trans (respects (c.step 0)).2
  have two : owner (c.row 2)=owner (c.row 1) :=
    (respects (c.step 2)).1.symm.trans (respects (c.step 1)).2
  intro i
  fin_cases i
  · rfl
  · exact one
  · exact two.trans one

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers

open SimpleGraph

/-- With two support rows, at most one common vertex suffices for an
acyclic incidence graph. This does not require evaluating the supports. -/
theorem pathIncidenceGraph_two_supports_acyclic {V : Type*} (supports : Fin 2 → List V)
    (unique : ∀ ⦃x y⦄, x∈supports 0 → x∈supports 1 → y∈supports 0 → y∈supports 1 → x=y) :
    (pathIncidenceGraph supports).IsAcyclic := by
  classical
  let G := pathIncidenceGraph supports
  have fromLeft {i : Fin 2} {z : Fin 2 ⊕ V} (adjacent : G.Adj (.inl i) z) :
      ∃ v, z=.inr v ∧ v∈supports i := by
    cases z with
    | inl j => exact adjacent.elim
    | inr v => exact ⟨v,rfl,adjacent⟩
  have fromRight {v : V} {z : Fin 2 ⊕ V} (adjacent : G.Adj (.inr v) z) :
      ∃ i, z=.inl i ∧ v∈supports i := by
    cases z with
    | inl i => exact ⟨i,rfl,adjacent⟩
    | inr w => exact adjacent.elim
  have noLeft {a : Fin 2} (w : G.Walk (.inl a) (.inl a)) (cycle : w.IsCycle) : False := by
    have three := cycle.three_le_length
    obtain ⟨x,one,xA⟩ := fromLeft (show G.Adj (.inl a) (w.getVert 1) by
      simpa using w.adj_getVert_succ (by omega : 0<w.length))
    obtain ⟨b,two,xB⟩ := fromRight (one ▸ w.adj_getVert_succ (by omega : 1<w.length))
    obtain ⟨y,threeV,yB⟩ := fromLeft (two ▸ w.adj_getVert_succ (by omega : 2<w.length))
    have four : 4≤w.length := by
      by_contra! tooShort
      have exactLength : w.length=3 := by omega
      have endpoint : w.getVert 3 = .inl a := exactLength ▸ w.getVert_length
      rw [threeV] at endpoint
      cases endpoint
    obtain ⟨c,fourV,yC⟩ := fromRight (threeV ▸ w.adj_getVert_succ (by omega : 3<w.length))
    have ab : a≠b := by
      intro same
      have vertices : w.getVert 0=w.getVert 2 := by simp [two,same]
      exact (by decide : (0:ℕ)≠2) (cycle.getVert_injOn'
        (show _≤w.length-1 by omega) (show _≤w.length-1 by omega) vertices)
    have bc : b≠c := by
      intro same
      have vertices : w.getVert 2=w.getVert 4 := by rw [two,fourV,same]
      exact cycle.getVert_sub_one_ne_getVert_add_one (i := 3) (by omega) vertices
    have ac : a=c := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    have xy : x≠y := by
      intro same
      have vertices : w.getVert 1=w.getVert 3 := by rw [one,threeV,same]
      exact (by decide : (1:ℕ)≠3) (cycle.getVert_injOn'
        (show _≤w.length-1 by omega) (show _≤w.length-1 by omega) vertices)
    rw [← ac] at yC
    fin_cases a <;> fin_cases b
    · exact ab rfl
    · exact xy (unique xA xB yC yB)
    · exact xy (unique xB xA yB yC)
    · exact ab rfl
  intro start w cycle
  cases start with
  | inl a => exact noLeft w cycle
  | inr v =>
    have three := cycle.three_le_length
    obtain ⟨a,one,_⟩ := fromRight (show G.Adj (.inr v) (w.getVert 1) by
      simpa using w.adj_getVert_succ (by omega : 0<w.length))
    have member : Sum.inl a∈w.support := one ▸ w.getVert_mem_support 1
    exact noLeft (w.rotate _ member) (cycle.rotate member)

theorem pathIncidenceGraph_two_supports_egirth_top {V : Type*} (supports : Fin 2 → List V)
    (unique : ∀ ⦃x y⦄, x∈supports 0 → x∈supports 1 → y∈supports 0 → y∈supports 1 → x=y) :
    (pathIncidenceGraph supports).egirth=⊤ :=
  (pathIncidenceGraph_two_supports_acyclic supports unique).egirth_eq_top

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

/-- The strict width margin after subtracting the integer peeling charge. -/
noncomputable def projectedSectionWidthScore (n p M L : ℕ) : ℝ :=
  (L:ℝ) - (L:ℝ)^2/(4*(((4*M/n)*n:ℕ):ℝ)) -
    (L:ℝ)^2/(4*(((4*M/p)*p:ℕ):ℝ)) - (frozenLowerPeelCharge n p M:ℝ)

private theorem projectedSection_width_scores_for_dense_floors {N offset : ℕ}
    (large : 400≤N) (offsetLower : 7≤offset) (offsetUpper : offset≤24) :
    let n := 2*N+9
    let p := 2*N+12
    let M := 34*N+24
    projectedSectionWidthScore n p M (17*N+12)<0 ∧
      0<projectedSectionWidthScore n p M (34*N+offset) := by
  dsimp only
  have vWidth : 4*(34*N+24)/(2*N+9)=67 := by
    rw [Nat.div_eq_iff (by omega : 0<2*N+9)]
    constructor <;> omega
  have pWidth : 4*(34*N+24)/(2*N+12)=67 := by
    rw [Nat.div_eq_iff (by omega : 0<2*N+12)]
    constructor <;> omega
  have vPeel : (34*N+24-1)/(4*(2*N+9))=4 := by
    rw [Nat.div_eq_iff (by omega : 0<4*(2*N+9))]
    constructor <;> omega
  have pPeel : (34*N+24-1)/(4*(2*N+12))=4 := by
    rw [Nat.div_eq_iff (by omega : 0<4*(2*N+12))]
    constructor <;> omega
  simp only [projectedSectionWidthScore,frozenLowerPeelCharge,vWidth,pWidth,vPeel,pPeel,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  let x : ℝ := N
  have big : 400≤x := by dsimp only [x]; exact_mod_cast large
  change
    (17*x+12) - (17*x+12)^2/(4*(67*(2*x+9))) - (17*x+12)^2/(4*(67*(2*x+12))) -
      ((2*x+9)*4+(2*x+12)*4)<0 ∧
    0<(34*x+(offset:ℝ)) - (34*x+(offset:ℝ))^2/(4*(67*(2*x+9))) - (34*x+(offset:ℝ))^2/(4*(67*(2*x+12))) -
      ((2*x+9)*4+(2*x+12)*4)
  have lower (a : ℝ) (small : a≤12) (pos : 0<2*x+a) :
      x/2≤(17*x+12)^2/(4*(67*(2*x+a))) := by
    apply (le_div_iff₀ (by positivity : 0<4*(67*(2*x+a)))).mpr
    nlinarith [mul_nonneg (show 0≤x by linarith) (show 0≤12-a by linarith)]
  have upperOffset : (offset:ℝ)≤24 := by exact_mod_cast offsetUpper
  have lowerOffset : (7:ℝ)≤offset := by exact_mod_cast offsetLower
  have upper (a : ℝ) (nonneg : 0≤a) (pos : 0<2*x+a) :
      (34*x+(offset:ℝ))^2/(4*(67*(2*x+a)))≤3*x := by
    have positive : 0<4*(67*(2*x+a)) := by positivity
    have square : (34*x+(offset:ℝ))^2≤(34*x+24)^2 := by
      have lo : 0≤34*x+(offset:ℝ) := by positivity
      have le : 34*x+(offset:ℝ)≤34*x+24 := by linarith only [upperOffset]
      exact pow_le_pow_left₀ lo le 2
    apply (div_le_iff₀ positive).mpr
    exact square.trans (by nlinarith [mul_nonneg (show 0≤x by linarith) nonneg])
  constructor
  · linarith only [lower 9 (by norm_num) (by linarith),lower 12 (by norm_num) (by linarith)]
  · linarith only [big,lowerOffset,upper 9 (by norm_num) (by linarith),upper 12 (by norm_num) (by linarith)]

/-- The two candidate floors for a dense two-support family have
opposite margins. This calculation uses the exact integral widths. -/
theorem projectedSection_width_scores_separate {N : ℕ} (large : 400≤N) :
    let n := 2*N+9
    let p := 2*N+12
    let M := 34*N+24
    projectedSectionWidthScore n p M (17*N+12)<0 ∧
      0<projectedSectionWidthScore n p M (34*N+7) :=
  projectedSection_width_scores_for_dense_floors large (by decide) (by decide)

end OnlineReachabilityPreservers.SourceAudit

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

private theorem sumListRows_left_before {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {left : I → List V} {right : J → List W} {i : I} (simple : (left i).Nodup) {x y : V}
    (step : Before (sumListRows left right) (.inl i) (.inl x) (.inl y)) :
    Before left i x y := by
  let project : V⊕W → V := Sum.elim id (fun _ => x)
  have undo : (sumListRows left right (.inl i)).map project=left i := by
    simp [sumListRows,project,List.map_map,Function.comp_def]
  simpa only [SourceAudit.BeforeIn,undo,project,Sum.elim_inl,id_eq] using
    listBefore_map project (undo.symm ▸ simple) step

/-- A directed triangle with its first row in the left disjoint
component has all three comparisons there. -/
theorem sumListRows_project_cycle_left {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {left : I → List V} {right : J → List W} (simple : ∀ i, (left i).Nodup)
    (cycle : DirectedRowTriangle (sumListRows left right)) {r : I} (first : cycle.row 0=.inl r) :
    ∃ localCycle : DirectedRowTriangle left,
      (∀ i, Sum.inl (localCycle.row i)=cycle.row i) ∧
      ∀ i, Sum.inl (localCycle.vertex i)=cycle.vertex i := by
  let rowTag : I⊕J → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let vertexTag : V⊕W → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have tagged {i x} (on : x∈sumListRows left right i) : vertexTag x=rowTag i := by
    cases i with
    | inl a =>
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (show x∈(left a).map Sum.inl from on)
      rfl
    | inr a =>
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (show x∈(right a).map Sum.inr from on)
      rfl
  have confined := cycle.owners_eq_of_comparison_tags rowTag vertexTag
    (fun step => ⟨tagged step.1,tagged step.2.1⟩)
  have rows (i : Fin 3) : ∃ a, Sum.inl a=cycle.row i := by
    have tag : rowTag (cycle.row i)=true := (confined i).trans (first ▸ rfl)
    cases rowEq : cycle.row i with
    | inl a => exact ⟨a,rfl⟩
    | inr a =>
      rw [rowEq] at tag
      cases tag
  have verts (i : Fin 3) : ∃ v, Sum.inl v=cycle.vertex i := by
    have tag : vertexTag (cycle.vertex i)=true := (tagged (cycle.step i).1).trans
      ((confined i).trans (first ▸ rfl))
    cases vertEq : cycle.vertex i with
    | inl v => exact ⟨v,rfl⟩
    | inr v =>
      rw [vertEq] at tag
      cases tag
  let localCycle : DirectedRowTriangle left :=
    { row := fun i => (rows i).choose
      vertex := fun i => (verts i).choose
      distinctRows := fun i j same => cycle.distinctRows
        (((rows i).choose_spec).symm.trans ((congrArg Sum.inl same).trans (rows j).choose_spec))
      step := fun i => sumListRows_left_before (right := right) (simple (rows i).choose) (by
        rw [(rows i).choose_spec,(verts i).choose_spec,(verts (i+1)).choose_spec]
        exact cycle.step i) }
  exact ⟨localCycle,fun i => (rows i).choose_spec,fun i => (verts i).choose_spec⟩

/-- Recover the cycle after swapping the component tags. -/
theorem sumListRows_project_cycle_right {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {left : I → List V} {right : J → List W} (simpleL : ∀ i, (left i).Nodup)
    (simpleR : ∀ i, (right i).Nodup) (cycle : DirectedRowTriangle (sumListRows left right))
    {r : J} (first : cycle.row 0=.inr r) :
    ∃ localCycle : DirectedRowTriangle right,
      (∀ i, Sum.inr (localCycle.row i)=cycle.row i) ∧
      ∀ i, Sum.inr (localCycle.vertex i)=cycle.vertex i := by
  let vertices : V⊕W ≃ W⊕V := Equiv.sumComm _ _
  let labels : I⊕J ≃ J⊕I := Equiv.sumComm _ _
  have simple (j : I⊕J) : ((sumListRows left right j).map vertices).Nodup := by
    cases j with
    | inl j => exact ((simpleL j).map Sum.inl_injective).map vertices.injective
    | inr j => exact ((simpleR j).map Sum.inr_injective).map vertices.injective
  have decoded (j : I⊕J) : (sumListRows left right j).map vertices=sumListRows right left (labels j) := by
    cases j <;> simp [sumListRows,vertices,labels,List.map_map,Function.comp_def]
  have steps {i x y} (step : Before (sumListRows left right) i x y) :
      Before (sumListRows right left) (labels i) (vertices x) (vertices y) := by
    simpa only [SourceAudit.BeforeIn,decoded] using listBefore_map vertices (simple i) step
  let swapCycle := cycle.project labels labels.injective vertices (fun {_ _ _} => steps)
  have swapFirst : swapCycle.row 0=.inl r := by
    change Sum.swap (cycle.row 0)=.inl r
    rw [first]
    rfl
  obtain ⟨localCycle,rows,verts⟩ := sumListRows_project_cycle_left simpleR swapCycle swapFirst
  refine ⟨localCycle,?_,?_⟩
  · intro i
    simpa [swapCycle,DirectedRowTriangle.project,labels] using congrArg Sum.swap (rows i)
  · intro i
    simpa [swapCycle,DirectedRowTriangle.project,vertices] using congrArg Sum.swap (verts i)

open Finset
open SourceAudit (benignHalfSixTriangleRows benignHalfSixTriangleRows_halfFree benignHalfSixBridge_fields benignHalfSixCycle_fields crossTerminalEmbed benignHalfSixTriangleRows_cross_support_one_duplicate)

private def paddedRows {N : ℕ} (filler : Fin N → List (Fin N)) (i : Fin (6+N)) :
    List (Fin (5+N)) :=
  (sumListRows benignHalfSixTriangleRows filler (finSumFinEquiv.symm i)).map finSumFinEquiv

private theorem paddedRows_simple {N : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (i : Fin (6+N)) : (paddedRows filler i).Nodup := by
  unfold paddedRows
  apply List.Nodup.map finSumFinEquiv.injective
  cases h : finSumFinEquiv.symm i with
  | inl left => exact (show ∀ j, (benignHalfSixTriangleRows j).Nodup by decide) left |>.map Sum.inl_injective
  | inr right => exact (simple right).map Sum.inr_injective

private theorem paddedRows_decodes {N : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) {i x y} (step : Before (paddedRows filler) i x y) :
    Before (sumListRows benignHalfSixTriangleRows filler)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
  have undo (j : Fin (6+N)) :
      (paddedRows filler j).map finSumFinEquiv.symm =
        sumListRows benignHalfSixTriangleRows filler (finSumFinEquiv.symm j) := by
    simp [paddedRows,List.map_map,Function.comp_def]
  have decodedSimple := (paddedRows_simple simple i).map finSumFinEquiv.symm.injective
  simpa only [SourceAudit.BeforeIn,undo] using listBefore_map finSumFinEquiv.symm decodedSimple step

private theorem paddedRows_fullBridge {N k d : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) (bound : d+2≤k)
    (bridge : Bridge (Before (paddedRows filler)) d) :
    ∃ localBridge : Bridge (Before benignHalfSixTriangleRows) d,
      Fin.castAdd N localBridge.river=bridge.river ∧
      (∀ i, Fin.castAdd N (localBridge.arc i)=bridge.arc i) ∧
      ∀ i, Fin.castAdd N (localBridge.vertex i)=bridge.vertex i := by
  let mapped := bridge.mapVertices finSumFinEquiv.symm finSumFinEquiv.symm.injective
    (after := fun i => Before (sumListRows benignHalfSixTriangleRows filler) (finSumFinEquiv.symm i))
    (fun _ _ _ => paddedRows_decodes simple)
  let decoded := mapped.mapPaths finSumFinEquiv.symm finSumFinEquiv.symm.injective
    (after := Before (sumListRows benignHalfSixTriangleRows filler)) (fun _ _ _ step => step)
  have simpleL : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  cases side : decoded.river with
  | inl r =>
    obtain ⟨localBridge,rivers,arcs,vertices⟩ := sumListRows_project_bridge_left simpleL decoded side
    refine ⟨localBridge,?_,?_,?_⟩
    · simpa [decoded,mapped,Bridge.mapVertices,Bridge.mapPaths] using congrArg finSumFinEquiv rivers
    · intro i
      simpa [decoded,mapped,Bridge.mapVertices,Bridge.mapPaths] using congrArg finSumFinEquiv (arcs i)
    · intro i
      simpa [decoded,mapped,Bridge.mapVertices,Bridge.mapPaths] using congrArg finSumFinEquiv (vertices i)
  | inr r =>
    obtain ⟨localBridge,_,_,_⟩ := sumListRows_project_bridge_right simpleL simple decoded side
    exact ((free bound).false localBridge).elim

private theorem paddedRows_halfFree {N k : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) :
    HalfBridgeFree (Before (paddedRows filler)) k := by
  intro d bound bridge earlier
  obtain ⟨localBridge,river,arcs,_⟩ := paddedRows_fullBridge simple free bound bridge
  apply benignHalfSixTriangleRows_halfFree k bound localBridge
  rw [← river,← arcs] at earlier
  exact earlier

private theorem paddedRows_cycle {N : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (girth : (6:ℕ∞)<(pathIncidenceGraph filler).egirth)
    (cycle : DirectedRowTriangle (paddedRows filler)) :
    ∃ localCycle : DirectedRowTriangle benignHalfSixTriangleRows,
      (∀ i, Fin.castAdd N (localCycle.row i)=cycle.row i) ∧
      ∀ i, Fin.castAdd N (localCycle.vertex i)=cycle.vertex i := by
  let decoded := cycle.project finSumFinEquiv.symm finSumFinEquiv.symm.injective
    finSumFinEquiv.symm (fun {_ _ _} => paddedRows_decodes simple)
  have simpleL : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  cases side : decoded.row 0 with
  | inl r =>
    obtain ⟨localCycle,rows,vertices⟩ := sumListRows_project_cycle_left simpleL decoded side
    refine ⟨localCycle,?_,?_⟩
    · intro i
      simpa [decoded,DirectedRowTriangle.project] using congrArg finSumFinEquiv (rows i)
    · intro i
      simpa [decoded,DirectedRowTriangle.project] using congrArg finSumFinEquiv (vertices i)
  | inr r =>
    obtain ⟨localCycle,_,_⟩ := sumListRows_project_cycle_right simpleL simple decoded side
    have impossible := localCycle.owners_eq_of_egirth id (fun {_ _} on => on) girth (0:Fin 3)
    exact ((show (0:Fin 3)≠2 by decide) (localCycle.distinctRows impossible)).elim

private theorem paddedRows_mem {N : ℕ} {filler : Fin N → List (Fin N)} {i x} :
    x∈paddedRows filler i ↔
      finSumFinEquiv.symm x∈sumListRows benignHalfSixTriangleRows filler (finSumFinEquiv.symm i) := by
  change x∈(_ : List (Fin 5 ⊕ Fin N)).map finSumFinEquiv ↔ _
  constructor
  · rintro present
    obtain ⟨a,on,eq⟩ := List.mem_map.mp present
    rw [← eq,Equiv.symm_apply_apply]
    exact on
  · exact fun on => List.mem_map.mpr ⟨_,on,finSumFinEquiv.apply_symm_apply _⟩

set_option synthInstance.maxSize 1024 in
private theorem paddedRows_unique_intersections {N : ℕ} {filler : Fin N → List (Fin N)}
    (girth : (4:ℕ∞)<(pathIncidenceGraph filler).egirth) :
    ∀ ⦃i j x y⦄, i≠j → x∈paddedRows filler i → x∈paddedRows filler j →
      y∈paddedRows filler i → y∈paddedRows filler j → x=y := by
  have companion : ∀ (i j : Fin 6) (x y : Fin 5), i≠j →
      x∈benignHalfSixTriangleRows i → x∈benignHalfSixTriangleRows j →
      y∈benignHalfSixTriangleRows i → y∈benignHalfSixTriangleRows j → x=y := by decide
  intro i j x y apart xi xj yi yj
  have different : finSumFinEquiv.symm i≠finSumFinEquiv.symm j :=
    fun same => apart (finSumFinEquiv.symm.injective same)
  have hxi := paddedRows_mem.mp xi
  have hxj := paddedRows_mem.mp xj
  have hyi := paddedRows_mem.mp yi
  have hyj := paddedRows_mem.mp yj
  apply finSumFinEquiv.symm.injective
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
    simp_all only [sumListRows,List.mem_map,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,exists_eq_right,and_false,exists_false]
  · exact companion _ _ _ _ (fun h => different (congrArg Sum.inl h)) hxi hxj hyi hyj
  · exact pathIncidenceGraph_unique_intersections_of_egirth girth (fun h => different (congrArg Sum.inr h)) hxi hxj hyi hyj

private theorem paddedRows_no_shared_return {N k : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) (cutoff : 3≤k)
    (girth : (6:ℕ∞)<(pathIncidenceGraph filler).egirth)
    (bridge : Bridge (Before (paddedRows filler)) 1)
    (cycle : DirectedRowTriangle (paddedRows filler)) (j : Fin 3) :
    ¬bridge.UsesRow (cycle.row j) := by
  obtain ⟨localBridge,river,arcs,_⟩ := paddedRows_fullBridge simple free cutoff bridge
  obtain ⟨localCycle,rows,_⟩ := paddedRows_cycle simple girth cycle
  obtain ⟨arc0,arc1,river3,_⟩ := benignHalfSixBridge_fields localBridge
  obtain ⟨lo0,lo1,lo2⟩ :=
    (benignHalfSixCycle_fields _ _ _ _ _ _ (localCycle.step 0) (localCycle.step 1) (localCycle.step 2)).1
  have low : localCycle.row j < 3 := by fin_cases j <;> assumption
  rintro (shared | ⟨i,shared⟩)
  · have equal : localCycle.row j=localBridge.river :=
      Fin.castAdd_injective _ N ((rows j).trans (shared.symm.trans river.symm))
    rw [equal,river3] at low
    exact (lt_irrefl _ low)
  · have equal : localCycle.row j=localBridge.arc i :=
      Fin.castAdd_injective _ N ((rows j).trans (shared.symm.trans (arcs i).symm))
    rw [equal] at low
    fin_cases i
    · change localBridge.arc 0 < 3 at low
      rw [arc0] at low
      exact (by decide : ¬(4:Fin 6)<3) low
    · change localBridge.arc 1 < 3 at low
      rw [arc1] at low
      exact (by decide : ¬(5:Fin 6)<3) low

private theorem paddedRows_terminal_order {N k : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) (cutoff : 3≤k)
    (girth : (6:ℕ∞)<(pathIncidenceGraph filler).egirth)
    (bridge : Bridge (Before (paddedRows filler)) 1)
    (cycle : DirectedRowTriangle (paddedRows filler)) (shared : bridge.vertex 2=cycle.vertex 0) :
    cycle.row 0≤cycle.row 2 := by
  obtain ⟨localBridge,_,_,vertsBridge⟩ := paddedRows_fullBridge simple free cutoff bridge
  obtain ⟨localCycle,rows,vertsCycle⟩ := paddedRows_cycle simple girth cycle
  have root : localCycle.vertex 0=2 := by
    rw [← (benignHalfSixBridge_fields localBridge).2.2.2]
    exact Fin.castAdd_injective _ N ((vertsCycle 0).trans (shared.symm.trans (vertsBridge 2).symm))
  obtain ⟨first,last⟩ :=
    (benignHalfSixCycle_fields _ _ _ _ _ _ (localCycle.step 0) (localCycle.step 1) (localCycle.step 2)).2 root
  rw [← rows 0,← rows 2,first,last]
  exact (by decide : (0:Fin 6)≤2)

private theorem paddedRows_jointCover {N k : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) (cutoff : 3≤k)
    (girth : (6:ℕ∞)<(pathIncidenceGraph filler).egirth) :
    HalfSixJointIncidenceCover (paddedRows filler) ∅ := by
  classical
  refine ⟨?_,?_⟩
  · intro edge on
    obtain ⟨pair,paired,placement⟩ := mem_biUnion.mp on
    obtain ⟨points,pointsOn,rfl⟩ := mem_image.mp placement
    obtain ⟨subset,twoCount⟩ := mem_powersetCard.mp pointsOn
    obtain ⟨x,y,apart,rfl⟩ := card_eq_two.mp twoCount
    have ordered := (mem_filter.mp paired).2
    have xOn := mem_inter.mp (subset (mem_insert_self _ _))
    have yOn := mem_inter.mp (subset (mem_insert_of_mem (mem_singleton_self _)))
    have short : (4:ℕ∞)<(pathIncidenceGraph filler).egirth := (by decide : (4:ℕ∞)≤6).trans_lt girth
    exact (apart (paddedRows_unique_intersections short ordered.ne
      (List.mem_toFinset.mp xOn.1) (List.mem_toFinset.mp xOn.2)
      (List.mem_toFinset.mp yOn.1) (List.mem_toFinset.mp yOn.2))).elim
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase _ (paddedRows_simple simple) ∅).mpr
    rw [show erasePieceIncidences (paddedRows filler) ∅=paddedRows filler by
      funext i
      simp [erasePieceIncidences]]
    refine ⟨?_,?_⟩
    · intro v pattern
      exact paddedRows_terminal_order simple free cutoff girth pattern.triangle
        (DirectedRowTriangle.ofTerminalPattern pattern) pattern.terminal
    · intro bridge cycle j interval
      exact paddedRows_no_shared_return simple free cutoff girth bridge cycle j interval.usesRow

private theorem paddedRows_mass {N : ℕ} {filler : Fin N → List (Fin N)}
    (width : ∀ i, (filler i).length=17) : (∑ i, (paddedRows filler i).length)=17*N+12 := by
  calc
    _ = ∑ i : Fin 6 ⊕ Fin N, (sumListRows benignHalfSixTriangleRows filler i).length :=
      Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun i => by simp [paddedRows])
    _ = (∑ i, (benignHalfSixTriangleRows i).length)+(∑ i, (filler i).length) := by
      rw [Fintype.sum_sum_type]
      simp [sumListRows]
    _ = _ := by
      rw [show (∑ i, (benignHalfSixTriangleRows i).length)=12 by decide]
      simp [width,Nat.mul_comm,Nat.add_comm]

private theorem paddedRows_role_disjoint {N k : ℕ} {filler : Fin N → List (Fin N)}
    (simple : ∀ i, (filler i).Nodup) (free : BridgeFree (Before filler) k) (cutoff : 3≤k)
    (girth : (6:ℕ∞)<(pathIncidenceGraph filler).egirth) :
    TemplateTerminalRolesDisjoint (paddedRows filler) := by
  intro bridge cycle backward shared
  exact (not_lt_of_ge (paddedRows_terminal_order simple free cutoff girth bridge cycle shared)) backward

private def paddedSupportLabels (N : ℕ) : Fin 9 ⊕ (Fin 2 × Fin N) ≃ Fin (2*N+9) :=
  (Equiv.sumCongr (Equiv.refl (Fin 9)) finProdFinEquiv).trans
    ((finSumFinEquiv : Fin 9 ⊕ Fin (2*N) ≃ _).trans (finCongr (Nat.add_comm _ _)))

private def paddedSupportEmbed {N : ℕ} (g : Fin 2) : Fin (5+N) ↪ Fin (2*N+9) :=
  finSumFinEquiv.symm.toEmbedding.trans (((crossTerminalEmbed g).sumMap
    (⟨fun x => (g,x),fun _ _ equal => congrArg Prod.snd equal⟩ : Fin N ↪ Fin 2 × Fin N)).trans (paddedSupportLabels N).toEmbedding)

private theorem paddedSupportEmbed_left {N : ℕ} (g : Fin 2) (x : Fin 5) :
    paddedSupportEmbed (N := N) g (Fin.castAdd N x) =
      paddedSupportLabels N (.inl (crossTerminalEmbed g x)) := by
  simp [paddedSupportEmbed]

private theorem paddedSupportEmbed_right {N : ℕ} (g : Fin 2) (x : Fin N) :
    paddedSupportEmbed g (Fin.natAdd 5 x) = paddedSupportLabels N (.inr (g,x)) := by
  simp [paddedSupportEmbed]
  rfl

private def paddedSupports (N : ℕ) (g : Fin 2) : List (Fin (2*N+9)) :=
  List.ofFn (paddedSupportEmbed g)

private theorem paddedSupport_overlap {N : ℕ} {v : Fin (2*N+9)}
    (left : v∈paddedSupports N 0) (right : v∈paddedSupports N 1) :
    v=paddedSupportLabels N (.inl 3) := by
  obtain ⟨x,leftEq⟩ := List.mem_ofFn.mp left
  obtain ⟨y,rightEq⟩ := List.mem_ofFn.mp right
  have overlap := leftEq.trans rightEq.symm
  cases hx : finSumFinEquiv.symm x with
  | inl a =>
    have xEq : x=Fin.castAdd N a := by
      rw [← finSumFinEquiv_apply_left,← hx,Equiv.apply_symm_apply]
    subst x
    cases hy : finSumFinEquiv.symm y with
    | inl b =>
      have yEq : y=Fin.castAdd N b := by
        rw [← finSumFinEquiv_apply_left,← hy,Equiv.apply_symm_apply]
      subst y
      rw [paddedSupportEmbed_left,paddedSupportEmbed_left] at overlap
      have eq := Sum.inl.inj ((paddedSupportLabels N).injective overlap)
      have only : ∀ x y, crossTerminalEmbed 0 x=crossTerminalEmbed 1 y → crossTerminalEmbed 0 x=3 := by decide
      rw [← leftEq,paddedSupportEmbed_left,only a b eq]
    | inr b =>
      have yEq : y=Fin.natAdd 5 b := by
        rw [← finSumFinEquiv_apply_right,← hy,Equiv.apply_symm_apply]
      subst y
      rw [paddedSupportEmbed_left,paddedSupportEmbed_right] at overlap
      cases (paddedSupportLabels N).injective overlap
  | inr a =>
    have xEq : x=Fin.natAdd 5 a := by
      rw [← finSumFinEquiv_apply_right,← hx,Equiv.apply_symm_apply]
    subst x
    cases hy : finSumFinEquiv.symm y with
    | inl b =>
      have yEq : y=Fin.castAdd N b := by
        rw [← finSumFinEquiv_apply_left,← hy,Equiv.apply_symm_apply]
      subst y
      rw [paddedSupportEmbed_right,paddedSupportEmbed_left] at overlap
      cases (paddedSupportLabels N).injective overlap
    | inr b =>
      have yEq : y=Fin.natAdd 5 b := by
        rw [← finSumFinEquiv_apply_right,← hy,Equiv.apply_symm_apply]
      subst y
      rw [paddedSupportEmbed_right,paddedSupportEmbed_right] at overlap
      have eq := congrArg Prod.fst (Sum.inr.inj ((paddedSupportLabels N).injective overlap))
      exact (by decide : (0:Fin 2)≠1) eq |>.elim

private theorem paddedSupports_girth (N : ℕ) : (pathIncidenceGraph (paddedSupports N)).egirth=⊤ := by
  apply pathIncidenceGraph_two_supports_egirth_top
  intro v w v0 v1 w0 w1
  exact (paddedSupport_overlap v0 v1).trans (paddedSupport_overlap w0 w1).symm

private theorem paddedRows_left_eq {N : ℕ} (filler : Fin N → List (Fin N)) (i : Fin 6) :
    paddedRows filler (Fin.castAdd N i)=(benignHalfSixTriangleRows i).map (Fin.castAdd N) := by
  simp [paddedRows,sumListRows,List.map_map,Function.comp_def]

private theorem paddedRows_right_eq {N : ℕ} (filler : Fin N → List (Fin N)) (i : Fin N) :
    paddedRows filler (Fin.natAdd 6 i)=(filler i).map (Fin.natAdd 5) := by
  simp [paddedRows,sumListRows,List.map_map,Function.comp_def]

private theorem paddedRows_inc_left {N : ℕ} (filler : Fin N → List (Fin N)) {i x y}
    (step : Before benignHalfSixTriangleRows i x y) :
    Before (paddedRows filler) (Fin.castAdd N i) (Fin.castAdd N x) (Fin.castAdd N y) := by
  rw [show Before (paddedRows filler) (Fin.castAdd N i) (Fin.castAdd N x) (Fin.castAdd N y) =
    Before (fun j => (benignHalfSixTriangleRows j).map (Fin.castAdd N)) i (Fin.castAdd N x) (Fin.castAdd N y) by
      simp only [SourceAudit.BeforeIn,paddedRows_left_eq]]
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  exact listBefore_map (Fin.castAdd N) ((simple i).map (Fin.castAdd_injective _ _)) step

private theorem paddedSupport_collisions {N : ℕ} (filler : Fin N → List (Fin N)) :
    terminalCollisionLabels (paddedRows filler) (paddedSupportEmbed (N := N)) =
      {paddedSupportLabels N (.inl 3)} := by
  classical
  apply Finset.Subset.antisymm
  · intro v on
    obtain ⟨early,late,ordered,bridge,cycle,_,last,root⟩ := (mem_filter.mp on).2
    have first : early=0 := by omega
    have second : late=1 := by omega
    subst early
    subst late
    exact mem_singleton.mpr (paddedSupport_overlap
      (List.mem_ofFn.mpr ⟨cycle.vertex 0,root⟩)
      (List.mem_ofFn.mpr ⟨bridge.vertex 2,last⟩))
  · intro v on
    rw [mem_singleton.mp on]
    have original : (3:Fin 9)∈terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed := by
      rw [benignHalfSixTriangleRows_cross_support_one_duplicate.1]
      exact mem_singleton_self _
    obtain ⟨early,late,ordered,bridge,cycle,backward,last,root⟩ := (mem_filter.mp original).2
    let mapped := bridge.mapVertices (Fin.castAdd N) (Fin.castAdd_injective _ _)
      (after := fun i => Before (paddedRows filler) (Fin.castAdd N i))
      (fun _ _ _ => paddedRows_inc_left filler)
    let liftedBridge := mapped.mapPaths (Fin.castAdd N) (Fin.castAdd_injective _ _)
      (after := Before (paddedRows filler)) (fun _ _ _ step => step)
    let liftedCycle := cycle.project (Fin.castAdd N) (Fin.castAdd_injective _ _)
      (Fin.castAdd N) (fun {_ _ _} => paddedRows_inc_left filler)
    apply mem_filter.mpr
    refine ⟨mem_univ _,early,late,ordered,liftedBridge,liftedCycle,backward,?_,?_⟩
    · change paddedSupportEmbed late (Fin.castAdd N (bridge.vertex 2))=_
      rw [paddedSupportEmbed_left,last]
    · change paddedSupportEmbed early (Fin.castAdd N (cycle.vertex 0))=_
      rw [paddedSupportEmbed_left,root]

private theorem paddedSupport_degree {N : ℕ} {filler : Fin N → List (Fin N)}
    (regular : ∀ v, (occurrences (fun i => (filler i).toFinset) v).card=17) (v : Fin (2*N+9)) :
    (occurrences (fun i => (supportTemplateRows (paddedRows filler) paddedSupportEmbed i).toFinset) v).card≤17 ∧
    (v=paddedSupportLabels N (.inl 3) →
      (occurrences (fun i => (supportTemplateRows (paddedRows filler) paddedSupportEmbed i).toFinset) v).card=6) := by
  classical
  let row (g : Fin 2) (i : Fin (6+N)) := finProdFinEquiv (g,i)
  let hit (i) : ℕ := if v∈supportTemplateRows (paddedRows filler) paddedSupportEmbed i then 1 else 0
  simp only [occurrences,card_filter,List.mem_toFinset]
  change (∑ i, hit i)≤17 ∧ (v=paddedSupportLabels N (.inl 3) → (∑ i, hit i)=6)
  have split :
      (∑ i, hit i)=(∑ g : Fin 2,
        ((∑ i : Fin 6, hit (row g (Fin.castAdd N i)))+(∑ i : Fin N, hit (row g (Fin.natAdd 6 i))))) := by
    calc
      _ = ∑ pair : Fin 2 × Fin (6+N), hit (finProdFinEquiv pair) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])
      _ = ∑ g : Fin 2, ∑ i : Fin (6+N), hit (row g i) := Fintype.sum_prod_type _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        calc
          _ = ∑ j : Fin 6 ⊕ Fin N, hit (row g (finSumFinEquiv j)) :=
            Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun j => by rw [Equiv.apply_symm_apply])
          _ = _ := by simp [Fintype.sum_sum_type]
  have left (g : Fin 2) (i : Fin 6) :
      supportTemplateRows (paddedRows filler) paddedSupportEmbed (row g (Fin.castAdd N i)) =
        (benignHalfSixTriangleRows i).map (fun x => paddedSupportLabels N (.inl (crossTerminalEmbed g x))) := by
    simp [row,supportTemplateRows,paddedRows_left_eq,List.map_map,Function.comp_def,paddedSupportEmbed_left]
  have right (g : Fin 2) (i : Fin N) :
      supportTemplateRows (paddedRows filler) paddedSupportEmbed (row g (Fin.natAdd 6 i)) =
        (filler i).map (fun x => paddedSupportLabels N (.inr (g,x))) := by
    simp [row,supportTemplateRows,paddedRows_right_eq,List.map_map,Function.comp_def,paddedSupportEmbed_right]
  obtain ⟨label,rfl⟩ := (paddedSupportLabels N).surjective v
  cases label with
  | inl x =>
    have zero (g : Fin 2) (i : Fin N) : hit (row g (Fin.natAdd 6 i))=0 := by
      unfold hit
      rw [right,ite_eq_right_iff]
      rintro on
      obtain ⟨p,_,eq⟩ := List.mem_map.mp on
      cases (paddedSupportLabels N).injective eq
    rw [split]
    simp only [zero,sum_const_zero,add_zero]
    constructor
    · calc
        _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 6, 1 := by
          apply Finset.sum_le_sum
          intro g _
          exact Finset.sum_le_sum fun i _ => by unfold hit; split <;> omega
        _ ≤ 17 := by simp
    · intro equal
      obtain rfl := Sum.inl.inj ((paddedSupportLabels N).injective equal)
      have hitEq (g : Fin 2) (i : Fin 6) :
          hit (row g (Fin.castAdd N i))=
            if ∃ y∈benignHalfSixTriangleRows i, crossTerminalEmbed g y=3 then 1 else 0 := by
        unfold hit
        rw [left]
        simp only [List.mem_map,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
      simp_rw [hitEq]
      decide
  | inr pair =>
    obtain ⟨owner,x⟩ := pair
    have leftZero (g : Fin 2) (i : Fin 6) : hit (row g (Fin.castAdd N i))=0 := by
      unfold hit
      rw [left,ite_eq_right_iff]
      rintro on
      obtain ⟨p,_,eq⟩ := List.mem_map.mp on
      cases (paddedSupportLabels N).injective eq
    have same (g : Fin 2) (i : Fin N) :
        hit (row g (Fin.natAdd 6 i))=if g=owner then (if x∈filler i then 1 else 0) else 0 := by
      unfold hit
      rw [right]
      by_cases equal : g=owner
      · subst g
        simp [List.mem_map]
      · simp [List.mem_map,Prod.mk.injEq,equal]
    refine ⟨?_,fun eq => (Sum.inr_ne_inl ((paddedSupportLabels N).injective eq)).elim⟩
    rw [split]
    simp only [leftZero,sum_const_zero,zero_add,same]
    have output : ∀ g : Fin 2, (∑ i : Fin N, if g=owner then (if x∈filler i then 1 else 0) else 0)=
        if g=owner then 17 else 0 := by
      intro g
      by_cases eq : g=owner
      · simpa only [eq,ite_true,occurrences,card_filter,List.mem_toFinset] using regular x
      · simp [eq]
    simp [output]


/-- The same dense family has one conflict at a vertex of degree six.
Only that vertex contributes, giving charge three and a sufficient floor
of the original mass minus three. -/
theorem exists_dense_proportional_section_separation (cutoff : ℕ) :
    ∃ N≥400, ∃ template : Fin (6+N) → List (Fin (5+N)),
      ∃ embed : Fin 2 → Fin (5+N) ↪ Fin (2*N+9),
        ∃ supports : Fin 2 → List (Fin (2*N+9)),
          let paths := supportTemplateRows template embed
          let M := 34*N+24
          (∀ i, (template i).Nodup) ∧ HalfSixJointIncidenceCover template ∅ ∧
          (∀ g x, embed g x∈supports g) ∧ (pathIncidenceGraph supports).egirth=⊤ ∧
          HalfBridgeFree (Before paths) cutoff ∧ (∑ i, (paths i).length)=M ∧
          (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤17) ∧
          terminalRefinementVertexBudget template embed=2*N+10 ∧
          (∀ v, terminalRefinementCopiesAt template embed v≤2) ∧
          (∃ v, terminalRefinementCopiesAt template embed v=2) ∧
          SourceAudit.projectedSectionWidthScore (2*N+9) (2*(6+N)) M (17*N+12)<0 ∧
          0<SourceAudit.projectedSectionWidthScore (2*N+9) (2*(6+N)) M (34*N+7) ∧
          rankedSectionLossCharge template ∅ embed=3 ∧
          0<SourceAudit.projectedSectionWidthScore (2*N+9) (2*(6+N)) M (34*N+21) ∧
          ∃ v≤2*N+9, ∃ q≤2*(6+N), ∃ clean : Fin q → List (Fin v),
            (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
            M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧
            frozenListCaps (2*N+9) (2*(6+N)) M clean := by
  let k := max cutoff 6
  obtain ⟨N,_,size,filler,_,valid,free,width,regular,girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth 17 k (by decide)
  have big : 400≤N := (by decide : 400≤Nat.factorial 17).trans size
  have short : 3≤k := (by decide : 3≤6).trans (le_max_right _ _)
  have high : (6:ℕ∞)<(pathIncidenceGraph filler).egirth := by
    have wide : 6≤2*k+4 := by omega
    exact (show (6:ℕ∞)≤((2*k+4:ℕ):ℕ∞) by exact_mod_cast wide).trans_lt girth
  let template := paddedRows filler
  let embed := @paddedSupportEmbed N
  let supports := paddedSupports N
  let M := 34*N+24
  have simple := fun i => paddedRows_simple (fun i => (valid i).2) i
  have cover := paddedRows_jointCover (fun i => (valid i).2) free short high
  have disjoint := paddedRows_role_disjoint (fun i => (valid i).2) free short high
  have covered (g : Fin 2) (x : Fin (5+N)) : embed g x∈supports g := List.mem_ofFn.mpr ⟨x,rfl⟩
  have tree : (pathIncidenceGraph supports).egirth=⊤ := paddedSupports_girth N
  have noHalf : HalfBridgeFree (Before (supportTemplateRows template embed)) k :=
    supportTemplateRows_halfFree template embed supports simple (paddedRows_halfFree (fun i => (valid i).2) free)
      covered (tree.symm ▸ ENat.natCast_lt_top _)
  have allowed : HalfBridgeFree (Before (supportTemplateRows template embed)) cutoff :=
    fun _ bound => noHalf (bound.trans (le_max_left _ _))
  have halfSix : HalfBridgeFree (Before (supportTemplateRows template embed)) 6 :=
    fun _ bound => noHalf (bound.trans (le_max_right _ _))
  have mass : 2*(∑ i, (template i).length)=M := by
    dsimp only [template,M]
    rw [paddedRows_mass width]
    omega
  have budget : terminalRefinementVertexBudget template embed=2*N+10 := by
    rw [terminalRefinementVertexBudget_eq_of_disjoint template embed disjoint,
      paddedSupport_collisions filler,card_singleton]
  have fibers (v : Fin (2*N+9)) : terminalRefinementCopiesAt template embed v≤2 :=
    terminalRefinementCopiesAt_le_two_of_disjoint template embed v disjoint
  have someTwo : ∃ v, terminalRefinementCopiesAt template embed v=2 := by
    by_contra! smaller
    have allOne (v : Fin (2*N+9)) : terminalRefinementCopiesAt template embed v≤1 := by
      have atMost := fibers v
      have unequal := smaller v
      omega
    have total : terminalRefinementVertexBudget template embed≤2*N+9 := calc
      _ = ∑ v, terminalRefinementCopiesAt template embed v := rfl
      _ ≤ ∑ _ : Fin (2*N+9), 1 := Finset.sum_le_sum fun v _ => allOne v
      _ = _ := by simp
    omega
  have degree (v) := (paddedSupport_degree regular v).1
  have unchanged : erasePieceIncidences template ∅=template := by
    funext i
    simp [erasePieceIncidences]
  have charge : rankedSectionLossCharge template ∅ embed=3 := by
    rw [rankedSectionLossCharge_eq_of_disjoint template ∅ embed (unchanged.symm ▸ disjoint),
      unchanged,paddedSupport_collisions filler,sum_singleton]
    rw [(paddedSupport_degree regular (paddedSupportLabels N (.inl 3))).2 rfl]
  have floor : (34*N+21)+rankedSectionLossCharge template ∅ embed≤
      2*(∑ j, (erasePieceIncidences template ∅ j).length) := by
    rw [charge,unchanged,mass]
  have rowBudget : 2*(6+N)=2*N+12 := by omega
  have margins := SourceAudit.projectedSection_width_scores_separate big
  rw [← rowBudget] at margins
  have improved := (SourceAudit.projectedSection_width_scores_for_dense_floors
    (offset := 21) big (by decide) (by decide)).2
  rw [← rowBudget] at improved
  have room := sub_pos.mp improved
  have positiveN : 0<2*N+9 := by omega
  have positiveP : 0<2*(6+N) := by omega
  have dense : 2*N+9≤2*(∑ i, (template i).length) := by rw [mass]; dsimp only [M]; omega
  have long : 2*(6+N)≤2*(∑ i, (template i).length) := by rw [mass]; dsimp only [M]; omega
  have cleaned := regularization_list_frozen_half_six_of_ranked_section_proportional
    template ∅ embed supports simple cover covered (tree.symm ▸ ENat.natCast_lt_top _)
    halfSix positiveN positiveP dense long floor (by rw [mass]; exact room)
  rw [mass] at cleaned
  exact ⟨N,big,template,embed,supports,simple,cover,covered,tree,allowed,
    (SourceAudit.supportTemplateRows_length_sum template embed).trans mass,
    degree,budget,fibers,someTwo,
    margins.1,margins.2,charge,improved,cleaned⟩

/-- Two high-girth supports can share exactly one conflicting label in a
dense family. The additive bound certifies an original-average witness
at cutoff six, while the uniform half-mass floor fails the width test. -/
theorem exists_dense_additive_section_separation (cutoff : ℕ) :
    ∃ N≥400, ∃ template : Fin (6+N) → List (Fin (5+N)),
      ∃ embed : Fin 2 → Fin (5+N) ↪ Fin (2*N+9),
        ∃ supports : Fin 2 → List (Fin (2*N+9)),
          let paths := supportTemplateRows template embed
          let M := 34*N+24
          (∀ i, (template i).Nodup) ∧ HalfSixJointIncidenceCover template ∅ ∧
          (∀ g x, embed g x∈supports g) ∧ (pathIncidenceGraph supports).egirth=⊤ ∧
          HalfBridgeFree (Before paths) cutoff ∧ (∑ i, (paths i).length)=M ∧
          (∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤17) ∧
          terminalRefinementVertexBudget template embed=2*N+10 ∧
          (∀ v, terminalRefinementCopiesAt template embed v≤2) ∧
          (∃ v, terminalRefinementCopiesAt template embed v=2) ∧
          SourceAudit.projectedSectionWidthScore (2*N+9) (2*(6+N)) M (17*N+12)<0 ∧
          0<SourceAudit.projectedSectionWidthScore (2*N+9) (2*(6+N)) M (34*N+7) ∧
          ∃ v≤2*N+9, ∃ q≤2*(6+N), ∃ clean : Fin q → List (Fin v),
            (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
            M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧
            frozenListCaps (2*N+9) (2*(6+N)) M clean := by
  obtain ⟨N,large,template,embed,supports,simple,cover,covered,girth,allowed,mass,degree,budget,
    fibers,someTwo,halfScore,additiveScore,_,_,witness⟩ :=
    exists_dense_proportional_section_separation cutoff
  exact ⟨N,large,template,embed,supports,simple,cover,covered,girth,allowed,mass,degree,budget,
    fibers,someTwo,halfScore,additiveScore,witness⟩

end OnlineReachabilityPreservers
