import Mathlib.Data.Bool.Basic
import OnlineReachabilityPreservers.BackwardCopyReturns
import OnlineReachabilityPreservers.HalfSixProjection

/-! Each original-width split can create a half-six bridge on its own,
even when all pairs of original rows intersect at most once. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

private def strictRowComparisons {n : ℕ} (row : List (Fin n)) : Arcs (Fin n) :=
  (row.toFinset ×ˢ row.toFinset).filter fun e => row.idxOf e.1 < row.idxOf e.2

private theorem mem_strictRowComparisons {n p : ℕ} {paths : Fin p → List (Fin n)}
    {i : Fin p} {x y : Fin n} :
    (x,y) ∈ strictRowComparisons (paths i) ↔ BeforeIn paths i x y := by
  simp [strictRowComparisons,BeforeIn,and_assoc]

/-- Record whether the prefix has already used the selected row.
The river and final row are absent, and the terminal has no outgoing comparisons. -/
private def bridgePrefixAvoiding {n p : ℕ} (paths : Fin p → List (Fin n))
    (tracked river last : Fin p) (terminal : Fin n) : Arcs (Fin n × Bool) :=
  (((univ : Finset (Fin p)).erase river).erase last).biUnion fun label =>
    ((strictRowComparisons (paths label) ×ˢ (univ : Finset (Bool × Bool))).filter fun entry =>
      entry.1.1 ≠ terminal ∧
        if label=tracked then entry.2=(false,true) else entry.2.1=entry.2.2).image
          fun entry => ((entry.1.1,entry.2.1),(entry.1.2,entry.2.2))

private def NoEarlierFinalPrefix {n p : ℕ} (paths : Fin p → List (Fin n)) (tracked : Fin p) : Prop :=
  ∀ (r a : Fin p), a<r →
    ∀ (river : strictRowComparisons (paths r)) (last : strictRowComparisons (paths a)),
      river.val.2=last.val.2 → ∀ used : Bool,
        (river.val.1,false) ∉ reaches (bridgePrefixAvoiding paths tracked r a river.val.2) (last.val.1,used)

private instance {n p : ℕ} (paths : Fin p → List (Fin n)) (tracked : Fin p) :
    Decidable (NoEarlierFinalPrefix paths tracked) := by
  unfold NoEarlierFinalPrefix
  infer_instance

/-- A certified absence of such prefixes rules out half-bridges at every cutoff. -/
private theorem halfFree_of_no_earlier_final_prefix {n p : ℕ} {paths : Fin p → List (Fin n)}
    {tracked : Fin p} (checked : NoEarlierFinalPrefix paths tracked) (k : ℕ) :
    HalfBridgeFree (BeforeIn paths) k := by
  classical
  intro d _ b earlier
  let r := b.river
  let a := b.arc (Fin.last d)
  let terminal := b.vertex (Fin.last (d+1))
  let v := b.vertex ∘ Fin.castSucc (n := d+1)
  let used (i : Fin (d+1)) : Bool := decide (∃ j : Fin d, j.val < i.val ∧ b.arc j.castSucc=tracked)
  let state (i : Fin (d+1)) := (v i,used i)
  have usedStart : used 0 = false := by simp [used]
  have atLast : BeforeIn paths a (v (Fin.last d)) terminal := by
    simpa only [v,a,terminal,Function.comp_apply,Fin.succ_last] using b.arcStep (Fin.last d)
  let river : strictRowComparisons (paths r) :=
    ⟨(v 0,terminal),(mem_strictRowComparisons).mpr b.riverStep⟩
  let last : strictRowComparisons (paths a) :=
    ⟨(v (Fin.last d),terminal),(mem_strictRowComparisons).mpr atLast⟩
  have step (i : Fin d) : Edge (bridgePrefixAvoiding paths tracked r a terminal)
      (state i.castSucc) (state i.succ) := by
    let label := b.arc i.castSucc
    have distinctLast : label≠a := by
      intro same
      have index := congrArg Fin.val (b.distinctArcs same)
      simp only [Fin.val_castSucc,Fin.val_last] at index
      exact i.isLt.ne index
    have comparison : BeforeIn paths label (v i.castSucc) (v i.succ) := by
      simpa only [v,label,Function.comp_apply,Fin.succ_castSucc] using b.arcStep i.castSucc
    have sourceAway : v i.castSucc≠terminal := by
      intro same
      have index := congrArg Fin.val (b.distinctVertices same)
      simp only [Fin.val_castSucc,Fin.val_last] at index
      have inRange := i.isLt
      omega
    have advances : if label=tracked then (used i.castSucc,used i.succ)=(false,true)
        else used i.castSucc=used i.succ := by
      by_cases on : label=tracked
      · rw [ite_eq_left on]
        apply Prod.ext
        · change used i.castSucc = false
          apply decide_eq_false_iff_not.mpr
          rintro ⟨j,earlier,hit⟩
          have same : b.arc j.castSucc=b.arc i.castSucc := hit.trans on.symm
          have index := congrArg Fin.val (b.distinctArcs same)
          simp only [Fin.val_castSucc] at earlier index
          omega
        · change used i.succ = true
          exact decide_eq_true_eq.mpr ⟨i,by simp,on⟩
      · rw [ite_eq_right on]
        apply Bool.decide_congr
        constructor
        · rintro ⟨j,earlier,hit⟩
          exact ⟨j,by simp only [Fin.val_castSucc,Fin.val_succ] at earlier ⊢; omega,hit⟩
        · rintro ⟨j,earlier,hit⟩
          have distinct : j ≠ i := fun eq =>
            on ((congrArg (fun j : Fin d => b.arc j.castSucc) eq).symm.trans hit)
          have values : j.val≠i.val := fun eq => distinct (Fin.ext eq)
          exact ⟨j,by simp only [Fin.val_castSucc,Fin.val_succ] at earlier ⊢; omega,hit⟩
    change (state i.castSucc,state i.succ) ∈ bridgePrefixAvoiding paths tracked r a terminal
    unfold bridgePrefixAvoiding
    refine mem_biUnion.mpr ⟨label,
      mem_erase.mpr ⟨distinctLast,mem_erase.mpr ⟨(b.river_ne_arc _).symm,mem_univ _⟩⟩,?_⟩
    exact mem_image.mpr ⟨((v i.castSucc,v i.succ),(used i.castSucc,used i.succ)),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_strictRowComparisons.mpr comparison,mem_univ _⟩,
        sourceAway,advances⟩,rfl⟩
  have route := mem_reaches.mpr (reachIn_sound (reachIn_of_fin_steps state step))
  apply checked r a earlier river last rfl (used (Fin.last d))
  simpa only [state,usedStart] using route

private theorem at_most_one_intersection {n p : ℕ} {paths : Fin p → List (Fin n)}
    (certified : ∀ a b : Fin p, a≠b → ((paths a).toFinset ∩ (paths b).toFinset).card≤1)
    {a b : Fin p} {x y : Fin n} (diff : a≠b) (xa : x∈paths a) (xb : x∈paths b)
    (ya : y∈paths a) (yb : y∈paths b) : x=y :=
  card_le_one_iff.mp (certified a b diff)
    (mem_inter.mpr ⟨List.mem_toFinset.mpr xa,List.mem_toFinset.mpr xb⟩)
    (mem_inter.mpr ⟨List.mem_toFinset.mpr ya,List.mem_toFinset.mpr yb⟩)

/-- A transitive triangle and a directed three-cycle meet at vertex two.
Two private outgoing edges fix the original width of that vertex. -/
def uniqueTerminalRows (i : Fin 8) : List (Fin 16) :=
  ![[4,2],[0,2],[2,5],[2,6],[0,1],[1,2],[2,3],[3,4]] i

set_option maxRecDepth 16000 in
theorem uniqueTerminalRows_halfFree (k : ℕ) : HalfBridgeFree (BeforeIn uniqueTerminalRows) k :=
  halfFree_of_no_earlier_final_prefix (tracked := 0) (by decide) k

theorem uniqueTerminalRows_unique {a b : Fin 8} {x y : Fin 16} (diff : a≠b)
    (xa : x∈uniqueTerminalRows a) (xb : x∈uniqueTerminalRows b)
    (ya : y∈uniqueTerminalRows a) (yb : y∈uniqueTerminalRows b) : x=y :=
  at_most_one_intersection (by decide) diff xa xb ya yb

theorem uniqueTerminalRows_widths :
    Function.Injective uniqueTerminalRows ∧ (∀ i, uniqueTerminalRows i≠[] ∧ (uniqueTerminalRows i).Nodup) ∧
    (let M := ∑ i, (uniqueTerminalRows i).length
     M=16 ∧ 4*M/16=4 ∧ 4*M/8=8 ∧ ∀ i, (uniqueTerminalRows i).length≤8) := by
  refine ⟨?_,by decide,by decide⟩
  intro a b same
  exact (by decide : ∀ x y : Fin 8, uniqueTerminalRows x=uniqueTerminalRows y → x=y) a b same

private abbrev TerminalCopy := ListVertexBlockIndex uniqueTerminalRows 4
private abbrev TerminalPiece := ListBlockIndex (splitListVertices uniqueTerminalRows 4) 8

set_option synthInstance.maxSize 1024 in
/-- Vertex copying creates the half-six detour finishing at the earlier
copy of vertex two. Every original row stays in one piece. -/
theorem uniqueTerminalRows_width_split_creates_half_six :
    ¬ HalfBridgeFree (BeforeIn (listRegularizedPaths uniqueTerminalRows 4 8)) 6 := by
  let vertices : Fin 6 → TerminalCopy :=
    ![⟨0,⟨0,by decide⟩⟩,⟨1,⟨0,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,
      ⟨3,⟨0,by decide⟩⟩,⟨4,⟨0,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩]
  let arcs : Fin 5 → TerminalPiece :=
    ![⟨4,⟨0,by decide⟩⟩,⟨5,⟨0,by decide⟩⟩,⟨6,⟨0,by decide⟩⟩,
      ⟨7,⟨0,by decide⟩⟩,⟨0,⟨0,by decide⟩⟩]
  let river : TerminalPiece := ⟨1,⟨0,by decide⟩⟩
  have vertexInj : ∀ i j, vertices i=vertices j → i=j := by decide
  have arcInj : ∀ i j, arcs i=arcs j → i=j := by decide
  have riverApart (i : Fin 5) : river≠arcs i := by
    have parents : ∀ j, river.fst≠(arcs j).fst := by decide
    exact fun equal => parents i (congrArg Sigma.fst equal)
  have riverStep : BeforeIn (listRegularizedPaths uniqueTerminalRows 4 8) river
      (vertices 0) (vertices (Fin.last 5)) := by
    unfold BeforeIn
    decide
  have arcSteps : ∀ i, BeforeIn (listRegularizedPaths uniqueTerminalRows 4 8)
      (arcs i) (vertices i.castSucc) (vertices i.succ) := by
    unfold BeforeIn
    decide
  have earlier : arcs (Fin.last 4)<river := Sigma.Lex.left _ _ (by decide : (0:Fin 8)<1)
  intro free
  exact free (by decide) ⟨vertices,arcs,river,fun {_ _} h => vertexInj _ _ h,
    fun {_ _} h => arcInj _ _ h,riverApart,riverStep,arcSteps⟩ earlier

/-- Only the ten-vertex row exceeds its original upper length width.
The singletons reduce the average without changing the comparisons. -/
def uniqueParentRows (i : Fin 12) : List (Fin 12) :=
  ![[4,5],[0,5],[1,2],[2,3],[3,4,6,7,8,9,10,11,0,1],
    [0],[1],[2],[3],[4],[5],[6]] i

set_option maxRecDepth 16000 in
theorem uniqueParentRows_halfFree (k : ℕ) : HalfBridgeFree (BeforeIn uniqueParentRows) k :=
  halfFree_of_no_earlier_final_prefix (tracked := 4) (by decide) k

theorem uniqueParentRows_unique {a b : Fin 12} {x y : Fin 12} (diff : a≠b)
    (xa : x∈uniqueParentRows a) (xb : x∈uniqueParentRows b)
    (ya : y∈uniqueParentRows a) (yb : y∈uniqueParentRows b) : x=y :=
  at_most_one_intersection (by decide) diff xa xb ya yb

theorem uniqueParentRows_widths :
    Function.Injective uniqueParentRows ∧ (∀ i, uniqueParentRows i≠[] ∧ (uniqueParentRows i).Nodup) ∧
    (let M := ∑ i, (uniqueParentRows i).length
     M=25 ∧ 4*M/12=8 ∧ (∀ v, (occurrences (fun i => (uniqueParentRows i).toFinset) v).card≤8) ∧
     ∀ i, 8<(uniqueParentRows i).length ↔ i=4) := by
  refine ⟨?_,by decide,by decide⟩
  intro a b same
  exact (by decide : ∀ x y : Fin 12, uniqueParentRows x=uniqueParentRows y → x=y) a b same

private abbrev ParentCopy := ListVertexBlockIndex uniqueParentRows 8
private abbrev ParentPiece := ListBlockIndex (splitListVertices uniqueParentRows 8) 8

set_option synthInstance.maxSize 1024 in
/-- Only the path width performs a split. The two pieces of row four
supply nonconsecutive arcs of the resulting half-six bridge. -/
theorem uniqueParentRows_width_split_creates_half_six :
    ¬ HalfBridgeFree (BeforeIn (listRegularizedPaths uniqueParentRows 8 8)) 6 := by
  let vertices : Fin 6 → ParentCopy :=
    ![⟨0,⟨0,by decide⟩⟩,⟨1,⟨0,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩,
      ⟨3,⟨0,by decide⟩⟩,⟨4,⟨0,by decide⟩⟩,⟨5,⟨0,by decide⟩⟩]
  let arcs : Fin 5 → ParentPiece :=
    ![⟨4,⟨1,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩,⟨3,⟨0,by decide⟩⟩,
      ⟨4,⟨0,by decide⟩⟩,⟨0,⟨0,by decide⟩⟩]
  let river : ParentPiece := ⟨1,⟨0,by decide⟩⟩
  have vertexInj : ∀ i j, vertices i=vertices j → i=j := by decide
  have arcInj : ∀ i j, arcs i=arcs j → i=j := by decide
  have riverApart (i : Fin 5) : river≠arcs i := by
    have parents : ∀ j, river.fst≠(arcs j).fst := by decide
    exact fun equal => parents i (congrArg Sigma.fst equal)
  have riverStep : BeforeIn (listRegularizedPaths uniqueParentRows 8 8) river
      (vertices 0) (vertices (Fin.last 5)) := by
    unfold BeforeIn
    decide
  have arcSteps : ∀ i, BeforeIn (listRegularizedPaths uniqueParentRows 8 8)
      (arcs i) (vertices i.castSucc) (vertices i.succ) := by
    unfold BeforeIn
    decide
  have earlier : arcs (Fin.last 4)<river := Sigma.Lex.left _ _ (by decide : (0:Fin 12)<1)
  intro free
  exact free (by decide) ⟨vertices,arcs,river,fun {_ _} h => vertexInj _ _ h,
    fun {_ _} h => arcInj _ _ h,riverApart,riverStep,arcSteps⟩ earlier

/-- The first example creates a half-six bridge without cutting any row. -/
theorem uniqueTerminalRows_no_path_cut : ∀ i : TerminalPiece, i.2.val = 0 := by decide

/-- The second example creates a half-six bridge without copying any vertex. -/
theorem uniqueParentRows_no_vertex_copy : ∀ v : ParentCopy, v.2.val = 0 := by decide

/-- Half exclusion through five survives the first exact width split. -/
theorem uniqueTerminalRows_width_split_halfFree_five :
    HalfBridgeFree (BeforeIn (listRegularizedPaths uniqueTerminalRows 4 8)) 5 :=
  listRegularizedPaths_halfFree_five_of_unique (fun i => (uniqueTerminalRows_widths.2.1 i).2)
    (uniqueTerminalRows_halfFree 5) (fun {_ _ _ _} => uniqueTerminalRows_unique) 4 8

/-- Half exclusion through five survives the second exact width split. -/
theorem uniqueParentRows_width_split_halfFree_five :
    HalfBridgeFree (BeforeIn (listRegularizedPaths uniqueParentRows 8 8)) 5 :=
  listRegularizedPaths_halfFree_five_of_unique (fun i => (uniqueParentRows_widths.2.1 i).2)
    (uniqueParentRows_halfFree 5) (fun {_ _ _ _} => uniqueParentRows_unique) 8 8

/-- Two alternating terminal patterns on disjoint sets of nonterminal vertices. -/
def doubleTerminalRows (i : Fin 12) : List (Fin 9) :=
  ![[4,0], [1,0], [8,0], [5,0], [1,2], [2,0], [0,3], [3,4], [5,6], [6,0], [0,7], [7,8]] i

set_option maxRecDepth 24000 in
theorem doubleTerminalRows_halfFree (k : ℕ) : HalfBridgeFree (BeforeIn doubleTerminalRows) k :=
  halfFree_of_no_earlier_final_prefix (tracked := 0) (by decide) k

theorem doubleTerminalRows_unique {i j : Fin 12} {x y : Fin 9} (different : i ≠ j)
    (xi : x ∈ doubleTerminalRows i) (xj : x ∈ doubleTerminalRows j)
    (yi : y ∈ doubleTerminalRows i) (yj : y ∈ doubleTerminalRows j) : x = y :=
  at_most_one_intersection (by decide) different xi xj yi yj

/-- Use the consecutive terminal groups of sizes three, two, and three. -/
def doubleTerminalAdaptiveRows (i : Fin 12) : List (Fin 11) :=
  ![[4,0], [1,0], [8,0], [5,9], [1,2], [2,9], [10,3], [3,4], [5,6], [6,10], [10,7], [7,8]] i

set_option maxRecDepth 24000 in
theorem doubleTerminalAdaptiveRows_halfFree (k : ℕ) :
    HalfBridgeFree (BeforeIn doubleTerminalAdaptiveRows) k :=
  halfFree_of_no_earlier_final_prefix (tracked := 0) (by decide) k

/-- The terminal example with a reversed row and two singleton arrivals. -/
def reversedPaddedTerminalRows (i : Fin 11) : List (Fin 9) :=
  ![[4,3],[0],[0],[4,2],[0,2],[2,5],[2,6],[0,1],[1,2],[2,3],[3,4]] i

set_option maxRecDepth 20000 in
/-- The earlier reverse comparison leaves the input half-bridge-free. -/
theorem reversedPaddedTerminalRows_halfFree (k : ℕ) : HalfBridgeFree (BeforeIn reversedPaddedTerminalRows) k :=
  halfFree_of_no_earlier_final_prefix (tracked := 0) (by decide +kernel) k

end OnlineReachabilityPreservers.SourceAudit
