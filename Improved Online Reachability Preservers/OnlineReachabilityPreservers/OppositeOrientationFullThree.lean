import OnlineReachabilityPreservers.FullSevenMirrorMiddle
import OnlineReachabilityPreservers.IncidenceFullThree
import OnlineReachabilityPreservers.IncidenceGirthCleaning
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! Keeping both directions of rows with no short incidence cycles. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Keep a forward and a reverse copy for each original row. -/
def bothRowOrientations {I V : Type*} (rows : I → List V) : I × Bool → List V
  | (i,false) => rows i
  | (i,true) => (rows i).reverse

@[simp] theorem mem_bothRowOrientations {I V : Type*} (rows : I → List V) (i : I × Bool)
    (v : V) : v ∈ bothRowOrientations rows i ↔ v ∈ rows i.1 := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [bothRowOrientations]

@[simp] theorem length_bothRowOrientations {I V : Type*} (rows : I → List V) (i : I × Bool) :
    (bothRowOrientations rows i).length = (rows i.1).length := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [bothRowOrientations]

theorem bothRowOrientations_simple {I V : Type*} {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (i : I × Bool) : (bothRowOrientations rows i).Nodup := by
  rcases i with ⟨i,b⟩
  cases b <;> simpa [bothRowOrientations] using simple i

private theorem before_in_reversed_row {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    (simple : (rows i).Nodup) {x y : V}
    (step : Before (fun r => (rows r).reverse) i x y) : Before rows i y x := by
  have xOn : x ∈ rows i := List.mem_reverse.mp step.1
  have yOn : y ∈ rows i := List.mem_reverse.mp step.2.1
  refine ⟨yOn,xOn,?_⟩
  have xFit := List.idxOf_lt_length_of_mem xOn
  have yFit := List.idxOf_lt_length_of_mem yOn
  have reverse : (rows i).reverse.idxOf x < (rows i).reverse.idxOf y := step.2.2
  rw [list_idxOf_reverse_of_nodup simple xOn, list_idxOf_reverse_of_nodup simple yOn] at reverse
  exact (show (rows i).idxOf y < (rows i).idxOf x by omega)

private theorem oriented_pair_eq {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) {i j : I × Bool} (parents : i.1 = j.1)
    {x y : V} (a : Before (bothRowOrientations rows) i x y)
    (b : Before (bothRowOrientations rows) j x y) : i = j := by
  rcases i with ⟨i,e⟩
  rcases j with ⟨j,f⟩
  change i = j at parents
  subst j
  cases e <;> cases f
  · rfl
  · exact (a.2.2.asymm (before_in_reversed_row (simple i) b).2.2).elim
  · exact (b.2.2.asymm (before_in_reversed_row (simple i) a).2.2).elim
  · rfl

/-- Taking both orientations preserves full-three exclusion when the
underlying rows have unique pair incidences and no incidence triangle. -/
theorem bothRowOrientations_full_three {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    BridgeFree (Before (bothRowOrientations rows)) 3 := by
  have present {i : I × Bool} {x y : V} (step : Before (bothRowOrientations rows) i x y) :
      x ∈ rows i.1 ∧ y ∈ rows i.1 :=
    ⟨(mem_bothRowOrientations rows i x).mp step.1, (mem_bothRowOrientations rows i y).mp step.2.1⟩
  intro d size
  refine ⟨fun h => ?_⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have a := present h.riverStep
    have b := present (h.arcStep 0)
    have equal := pair (listBefore_ne h.riverStep) a.1 a.2 b.1 b.2
    exact h.river_ne_arc 0 (oriented_pair_eq simple equal h.riverStep (h.arcStep 0))
  · let a := h.arc 0
    let b := h.arc 1
    let r := h.river
    have ab : a ≠ b := h.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1)
    have ra : r ≠ a := h.river_ne_arc 0
    have rb : r ≠ b := h.river_ne_arc 1
    have xz : h.vertex 0 ≠ h.vertex 2 := listBefore_ne h.riverStep
    have xy : h.vertex 0 ≠ h.vertex 1 := listBefore_ne (h.arcStep 0)
    have yz : h.vertex 1 ≠ h.vertex 2 := listBefore_ne (h.arcStep 1)
    obtain ⟨ax,ay⟩ := present (h.arcStep 0)
    obtain ⟨by_,bz⟩ := present (h.arcStep 1)
    obtain ⟨rx,rz⟩ := present h.riverStep
    have impossible (sameA : r.1 = a.1) (sameB : r.1 = b.1) : False := by
      have raBit : r.2 ≠ a.2 := fun eq => ra (Prod.ext sameA eq)
      have rbBit : r.2 ≠ b.2 := fun eq => rb (Prod.ext sameB eq)
      have abBit : a.2 ≠ b.2 := fun eq => ab (Prod.ext (sameA.symm.trans sameB) eq)
      exact (by decide : ∀ a b r : Bool, r ≠ a → r ≠ b → a ≠ b → False) _ _ _ raBit rbBit abBit
    by_cases a_eq_b : a.1 = b.1
    · have r_eq_a : r.1 = a.1 := pair xz rx rz ax (a_eq_b.symm ▸ bz)
      exact impossible r_eq_a (r_eq_a.trans a_eq_b)
    by_cases r_eq_a : r.1 = a.1
    · exact impossible r_eq_a (pair yz (r_eq_a.symm ▸ ay) rz by_ bz)
    by_cases r_eq_b : r.1 = b.1
    · exact impossible (pair xy rx (r_eq_b.symm ▸ by_) ax ay) r_eq_b
    exact triangle a_eq_b r_eq_a r_eq_b xy yz xz ax ay by_ bz rx rz

theorem bothRowOrientations_injective {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (long : ∀ i, 2 ≤ (rows i).length)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i)) :
    Function.Injective (bothRowOrientations rows) := by
  intro i j eq
  let doubled := bothRowOrientations rows
  have enough : 2 ≤ (doubled i).length := by simpa [doubled] using long i.1
  let x := (doubled i)[0]'(by omega)
  let y := (doubled i)[1]'(by omega)
  have xOn : x ∈ doubled i := List.getElem_mem _
  have yOn : y ∈ doubled i := List.getElem_mem _
  have step : Before doubled i x y := by
    refine ⟨xOn,yOn,?_⟩
    dsimp [SourceAudit.BeforeIn,x,y]
    have nodup : (doubled i).Nodup := bothRowOrientations_simple simple i
    rw [nodup.idxOf_getElem 0 (by omega), nodup.idxOf_getElem 1 (by omega)]
    decide
  change doubled i = doubled j at eq
  have other : Before doubled j x y := by simpa only [SourceAudit.BeforeIn, ← eq] using step
  have parent : i.1 = j.1 := pair (listBefore_ne step)
    ((mem_bothRowOrientations rows i x).mp xOn) ((mem_bothRowOrientations rows i y).mp yOn)
    ((mem_bothRowOrientations rows j x).mp other.1) ((mem_bothRowOrientations rows j y).mp other.2.1)
  exact oriented_pair_eq simple parent step other

private theorem exists_rowOrientation_before {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i : I} (simple : (rows i).Nodup) {x y : V} (xOn : x ∈ rows i) (yOn : y ∈ rows i)
    (apart : x ≠ y) :
    ∃ orientation : Bool, Before (bothRowOrientations rows) (i,orientation) x y := by
  rcases listBefore_total xOn yOn apart with forward | backward
  · exact ⟨false,forward⟩
  · refine ⟨true,?_⟩
    have reversedSimple : ((fun r => (rows r).reverse) i).Nodup := List.nodup_reverse.mpr simple
    have step : Before (fun r => ((rows r).reverse).reverse) i y x := by
      simpa only [SourceAudit.BeforeIn,List.reverse_reverse] using backward
    exact before_in_reversed_row reversedSimple step

/-- Unique pair incidences and triangle exclusion characterize when both
orientations of every simple row together exclude full bridges through three. -/
theorem bothRowOrientations_full_three_iff {I V : Type*} [DecidableEq V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup) :
    BridgeFree (Before (bothRowOrientations rows)) 3 ↔
      IncidencePairUnique (fun i v => v ∈ rows i) ∧ IncidenceNoTriangle (fun i v => v ∈ rows i) := by
  refine ⟨?_,fun ⟨pair,triangle⟩ => bothRowOrientations_full_three simple pair triangle⟩
  intro free
  constructor
  · intro a b x y apart ax ay bx by_
    by_contra different
    obtain ⟨left,arc⟩ := exists_rowOrientation_before (simple a) ax ay apart
    obtain ⟨right,river⟩ := exists_rowOrientation_before (simple b) bx by_ apart
    let bridge : Bridge (Before (bothRowOrientations rows)) 0 :=
      ⟨![x,y],![(a,left)],(b,right),
        by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all,
        by intro i j _; fin_cases i; fin_cases j; rfl,
        by intro i; fin_cases i; exact fun eq => different (congrArg Prod.fst eq).symm,
        river,by intro i; fin_cases i; exact arc⟩
    exact (free (by decide : 0+2≤3)).elim bridge
  · intro a b r x y z ab ra rb xy yz xz ax ay by_ bz rx rz
    obtain ⟨first,left⟩ := exists_rowOrientation_before (simple a) ax ay xy
    obtain ⟨last,right⟩ := exists_rowOrientation_before (simple b) by_ bz yz
    obtain ⟨direct,river⟩ := exists_rowOrientation_before (simple r) rx rz xz
    let bridge := threeListBridge
      (fun eq => ab (congrArg Prod.fst eq))
      (fun eq => ra (congrArg Prod.fst eq))
      (fun eq => rb (congrArg Prod.fst eq)) left right river
    exact (free (by decide : 1+2≤3)).elim bridge

private theorem same_parent_orientations_no_bridge {I V : Type*} [DecidableEq V]
    {rows : I → List V} {d : ℕ} (simple : ∀ i, (rows i).Nodup)
    (b : Bridge (Before (bothRowOrientations rows)) d)
    (same : ∀ i, (b.arc i).1 = b.river.1) : False := by
  by_cases zero : d = 0
  · subst d
    exact b.river_ne_arc 0
      (oriented_pair_eq simple (same 0).symm b.riverStep (b.arcStep 0))
  let a : Fin (d+1) := ⟨0,by omega⟩
  let c : Fin (d+1) := ⟨1,by omega⟩
  have ac : a ≠ c := by
    intro eq
    have val := congrArg Fin.val eq
    simp [a,c] at val
  have raBit : b.river.2 ≠ (b.arc a).2 := fun eq =>
    b.river_ne_arc a (Prod.ext (same a).symm eq)
  have rcBit : b.river.2 ≠ (b.arc c).2 := fun eq =>
    b.river_ne_arc c (Prod.ext (same c).symm eq)
  have acBit : (b.arc a).2 ≠ (b.arc c).2 := fun eq =>
    b.distinctArcs.ne ac (Prod.ext ((same a).trans (same c).symm) eq)
  exact (by decide : ∀ a c r : Bool, r ≠ a → r ≠ c → a ≠ c → False) _ _ _ raBit rcBit acBit

/-- With sufficiently large incidence girth, the same two orientations
preserve full exclusion through the prescribed cutoff. -/
theorem bothRowOrientations_full_of_incidence_girth {I V : Type*} [DecidableEq V]
    {rows : I → List V} {cutoff : ℕ} (simple : ∀ i, (rows i).Nodup)
    (girth : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph rows).egirth) :
    BridgeFree (Before (bothRowOrientations rows)) cutoff := by
  intro d fits
  refine ⟨fun b => ?_⟩
  have same := b.owners_eq_river_of_egirth Prod.fst
    (fun {i x} on => (mem_bothRowOrientations rows i x).mp on) fits girth
  exact same_parent_orientations_no_bridge simple b same

/-- Keep every forward row and the reverse copies of the selected rows. -/
def selectedRowOrientations {I V : Type*} (rows : I → List V) (selected : I → Prop) :
    {tag : I × Bool // tag.2 = true → selected tag.1} → List V :=
  fun tag => bothRowOrientations rows tag.val

/-- Full exclusion is preserved by adding the reverse copies of rows whose
incidence vertices lie on no cycles of at most twice the cutoff. -/
theorem selectedRowOrientations_full_of_no_short_cycles {I V : Type*} [DecidableEq V]
    {rows : I → List V} {cutoff : ℕ} {selected : I → Prop} (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) cutoff)
    (safe : ∀ i, selected i → NoShortCycleAt (pathIncidenceGraph rows) cutoff (.inl i)) :
    BridgeFree (Before (selectedRowOrientations rows selected)) cutoff := by
  intro d fits
  refine ⟨fun bridge => ?_⟩
  let b := bridge.mapPaths Subtype.val Subtype.val_injective
    (after := Before (bothRowOrientations rows)) (fun _ _ _ step => step)
  by_cases reversed : ∃ tag, tag.2 = true ∧ (tag = b.river ∨ ∃ i, tag = b.arc i)
  · obtain ⟨tag,reverse,used⟩ := reversed
    have picked : selected tag.1 := by
      obtain river | ⟨i,arc⟩ := used
      · subst tag
        exact bridge.river.property reverse
      · subst tag
        exact (bridge.arc i).property reverse
    have same := b.owners_eq_river_of_one_owner_no_short_cycle Prod.fst
      (fun {i x} on => (mem_bothRowOrientations rows i x).mp on) fits tag used (safe _ picked)
    exact same_parent_orientations_no_bridge simple b same
  have forward (tag : I × Bool) (used : tag = b.river ∨ ∃ i, tag = b.arc i) : tag.2 = false := by
    cases h : tag.2
    · rfl
    · exact (reversed ⟨tag,h,used⟩).elim
  have riverForward := forward b.river (Or.inl rfl)
  have arcForward (i) := forward (b.arc i) (Or.inr ⟨i,rfl⟩)
  have beforeForward {tag : I × Bool} {x y : V} (h : tag.2 = false)
      (step : Before (bothRowOrientations rows) tag x y) : Before rows tag.1 x y := by
    rcases tag with ⟨j,dir⟩
    cases h
    exact step
  exact (free fits).elim {
    vertex := b.vertex
    arc := fun i => (b.arc i).1
    river := b.river.1
    distinctVertices := b.distinctVertices
    distinctArcs := fun i j equal => b.distinctArcs (Prod.ext equal ((arcForward i).trans (arcForward j).symm))
    river_ne_arc := fun i equal => b.river_ne_arc i (Prod.ext equal (riverForward.trans (arcForward i).symm))
    riverStep := beforeForward riverForward b.riverStep
    arcStep := fun i => beforeForward (arcForward i) (b.arcStep i) }

private theorem orient_membership_bridge {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) {d : ℕ}
    (b : Bridge (fun i x y => x ∈ rows i ∧ y ∈ rows i) d) :
    Nonempty (Bridge (Before (bothRowOrientations rows)) d) := by
  classical
  have arc (i : Fin (d+1)) : ∃ dir, Before (bothRowOrientations rows) (b.arc i, dir)
      (b.vertex i.castSucc) (b.vertex i.succ) :=
    exists_rowOrientation_before (simple _) (b.arcStep i).1 (b.arcStep i).2
      (b.distinctVertices.ne i.castSucc_lt_succ.ne)
  obtain ⟨dir,arcStep⟩ := Classical.axiomOfChoice arc
  obtain ⟨rev,riverStep⟩ := exists_rowOrientation_before (simple _) b.riverStep.1 b.riverStep.2
    (b.distinctVertices.ne (by simp))
  exact ⟨{
    vertex := b.vertex
    arc := fun i => (b.arc i,dir i)
    river := (b.river,rev)
    distinctVertices := b.distinctVertices
    distinctArcs := fun _ _ eq => b.distinctArcs (congrArg Prod.fst eq)
    river_ne_arc := fun i eq => b.river_ne_arc i (congrArg Prod.fst eq)
    riverStep := riverStep
    arcStep := arcStep }⟩

private theorem membership_bridge_of_incidence_cycle {I V : Type*} {rows : I → List V}
    {start : I ⊕ V} (walk : (pathIncidenceGraph rows).Walk start start) (cycle : walk.IsCycle) :
    ∃ d, 2*(d+2) = walk.length ∧ Nonempty (Bridge (fun i x y => x ∈ rows i ∧ y ∈ rows i) d) := by
  classical
  have cornerOn : ∃ root : V, Sum.inr root ∈ walk.support := by
    cases start with
    | inr root => exact ⟨root,walk.start_mem_support⟩
    | inl owner =>
      have adjacent := walk.adj_getVert_succ (i := 0) (by have := cycle.three_le_length; omega)
      rw [SimpleGraph.Walk.getVert_zero,zero_add] at adjacent
      cases eq : walk.getVert 1 with
      | inl row =>
        have impossible : (pathIncidenceGraph rows).Adj (Sum.inl owner) (Sum.inl row) := eq ▸ adjacent
        exact impossible.elim
      | inr root => exact ⟨root,eq ▸ walk.getVert_mem_support 1⟩
  obtain ⟨root,on⟩ := cornerOn
  let w := walk.rotate (Sum.inr root) on
  have wc : w.IsCycle := cycle.rotate on
  have length : w.length = walk.length := SimpleGraph.Walk.length_rotate _ _ _
  have even (j : ℕ) (fits : 2*j ≤ w.length) : ∃ x : V, w.getVert (2*j) = Sum.inr x := by
    induction j with
    | zero => exact ⟨root,by simp⟩
    | succ j ih =>
      obtain ⟨x,first⟩ := ih (by omega)
      have firstStep := w.adj_getVert_succ (i := 2*j) (by omega)
      have secondStep := w.adj_getVert_succ (i := 2*j+1) (by omega)
      rw [first] at firstStep
      cases middle : w.getVert (2*j+1) with
      | inr y =>
        have impossible : (pathIncidenceGraph rows).Adj (Sum.inr x) (Sum.inr y) := middle ▸ firstStep
        exact impossible.elim
      | inl row =>
        rw [middle,show 2*j+1+1 = 2*(j+1) by omega] at secondStep
        cases last : w.getVert (2*(j+1)) with
        | inl owner =>
          have impossible : (pathIncidenceGraph rows).Adj (Sum.inl row) (Sum.inl owner) := last ▸ secondStep
          exact impossible.elim
        | inr y => exact ⟨y,rfl⟩
  have odd (j : ℕ) (fits : 2*j < w.length) : ∃ i : I, w.getVert (2*j+1) = Sum.inl i := by
    obtain ⟨x,first⟩ := even j fits.le
    have step := w.adj_getVert_succ (i := 2*j) fits
    rw [first] at step
    cases middle : w.getVert (2*j+1) with
    | inr y =>
      have impossible : (pathIncidenceGraph rows).Adj (Sum.inr x) (Sum.inr y) := middle ▸ step
      exact impossible.elim
    | inl i => exact ⟨i,rfl⟩
  have evenLength : 2*(w.length/2) = w.length := by
    by_contra!
    have last : 2*(w.length/2)+1 = w.length := by omega
    obtain ⟨i,row⟩ := odd (w.length/2) (by omega)
    rw [last,SimpleGraph.Walk.getVert_length] at row
    cases row
  let d := w.length/2-2
  have size : 2*(d+2) = w.length := by
    have lower := wc.three_le_length
    dsimp only [d]; omega
  let corners (j : Fin (d+2)) := (even j (by have := j.isLt; omega)).choose
  let owners (j : Fin (d+2)) := (odd j (by have := j.isLt; omega)).choose
  have atCorner (j : Fin (d+2)) : w.getVert (2*j.val) = Sum.inr (corners j) := (even j (by have := j.isLt; omega)).choose_spec
  have atOwner (j : Fin (d+2)) : w.getVert (2*j.val+1) = Sum.inl (owners j) := (odd j (by have := j.isLt; omega)).choose_spec
  have cornersDistinct : Function.Injective corners := by
    intro i j eq
    have pos := i.isLt
    have pos' := j.isLt
    have same := wc.getVert_injOn' (show 2*i.val ≤ w.length-1 by omega)
      (show 2*j.val ≤ w.length-1 by omega) ((atCorner i).trans ((congrArg Sum.inr eq).trans (atCorner j).symm))
    exact Fin.ext (by omega)
  have ownersDistinct : Function.Injective owners := by
    intro i j eq
    have pos := i.isLt
    have pos' := j.isLt
    have same := wc.getVert_injOn' (show 2*i.val+1 ≤ w.length-1 by omega)
      (show 2*j.val+1 ≤ w.length-1 by omega) ((atOwner i).trans ((congrArg Sum.inl eq).trans (atOwner j).symm))
    exact Fin.ext (by omega)
  have first (j : Fin (d+2)) : corners j ∈ rows (owners j) := by
    have step := w.adj_getVert_succ (i := 2*j.val) (by have := j.isLt; omega)
    rw [atCorner j, atOwner j] at step
    exact step
  have next (j : Fin (d+1)) : corners j.succ ∈ rows (owners j.castSucc) := by
    have step := w.adj_getVert_succ (i := 2*j.val+1) (by have := j.isLt; omega)
    rw [show 2*j.val+1 = 2*j.castSucc.val+1 by rfl,atOwner j.castSucc,
      show 2*j.castSucc.val+1+1 = 2*j.succ.val by simp; omega, atCorner j.succ] at step
    exact step
  have wrap : corners 0 ∈ rows (owners (Fin.last (d+1))) := by
    let j := Fin.last (d+1)
    have step := w.adj_getVert_succ (i := 2*j.val+1) (by have := j.isLt; omega)
    have endIndex : 2*j.val+1+1 = w.length := by simp [j]; omega
    rw [atOwner j,endIndex,SimpleGraph.Walk.getVert_length] at step
    have base : root = corners 0 := by
      have initial := atCorner 0
      simpa using initial
    exact base ▸ step
  refine ⟨d,size.trans length,⟨{
    vertex := corners
    arc := owners ∘ Fin.castSucc
    river := owners (Fin.last (d+1))
    distinctVertices := cornersDistinct
    distinctArcs := ownersDistinct.comp (Fin.castSucc_injective _)
    river_ne_arc := fun j eq => (Fin.ne_of_lt (Fin.castSucc_lt_last j)) (ownersDistinct eq).symm
    riverStep := ⟨wrap,first _⟩
    arcStep := fun j => ⟨first _,next j⟩ }⟩⟩

/-- Excluding full bridges in both orientations is equivalent to exclusion
of incidence cycles up to twice the cutoff. -/
theorem bothRowOrientations_full_iff_incidence_girth {I V : Type*} [DecidableEq V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup) (cutoff : ℕ) :
    BridgeFree (Before (bothRowOrientations rows)) cutoff ↔
      ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph rows).egirth := by
  refine ⟨?_,bothRowOrientations_full_of_incidence_girth simple⟩
  intro free
  by_contra! short
  have hasCycle : ¬ (pathIncidenceGraph rows).IsAcyclic := by
    intro acyclic
    rw [acyclic.egirth_eq_top] at short
    exact ENat.natCast_ne_top _ (top_le_iff.mp short)
  obtain ⟨start,walk,cycle,minLength⟩ := SimpleGraph.exists_egirth_eq_length.mpr hasCycle
  obtain ⟨d,length,bridge⟩ := membership_bridge_of_incidence_cycle walk cycle
  have fits : d+2 ≤ cutoff := by
    rw [minLength] at short
    have le : walk.length ≤ 2*cutoff := by exact_mod_cast short
    omega
  exact bridge.elim (fun b => (orient_membership_bridge simple b).elim (free fits).false)

/-- Reindex both orientations of a regular family after proving full exclusion. -/
theorem regular_rows_in_both_orientations {n p length degree cutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (orientedFree : BridgeFree (Before (bothRowOrientations rows)) cutoff) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) cutoff ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out := by
  classical
  let label := Fintype.equivFinOfCardEq (α := Fin p × Bool)
    (by simp [Nat.mul_comm] : Fintype.card (Fin p × Bool) = 2*p)
  let out (i : Fin (2*p)) := bothRowOrientations rows (label.symm i)
  have outSimple (i) : (out i).Nodup := bothRowOrientations_simple simple _
  have outLengths (i) : (out i).length = length := by simp [out,lengths]
  have injective : Function.Injective out :=
    (bothRowOrientations_injective simple (fun i => (lengths i).symm ▸ long) pair).comp label.symm.injective
  have free : BridgeFree (Before out) cutoff := by
    intro d fits
    refine ⟨fun bridge => (orientedFree fits).elim ?_⟩
    exact bridge.mapPaths label.symm label.symm.injective (fun _ _ _ step => step)
  have outDegree (v) : (occurrences (fun i => (out i).toFinset) v).card = 2*degree := by
    have census : occurrences (fun i => (out i).toFinset) v =
        (occurrences (fun i => (rows i).toFinset) v ×ˢ (univ : Finset Bool)).map label.toEmbedding := by
      ext i
      rw [mem_occurrences,List.mem_toFinset]
      change v ∈ bothRowOrientations rows (label.symm i) ↔ _
      rw [mem_bothRowOrientations]
      simp only [mem_map,mem_product,mem_occurrences,List.mem_toFinset,mem_univ,and_true]
      constructor
      · intro h
        exact ⟨label.symm i,h,label.apply_symm_apply i⟩
      · rintro ⟨j,h,eq⟩
        change label j = i at eq
        simpa only [← eq,Equiv.symm_apply_apply] using h
    rw [census,card_map,card_product,degrees,card_univ,Fintype.card_bool,Nat.mul_comm]
  have caps : listOutputAverageCaps out := by
    apply listOutputAverageCaps_of_widths out outSimple (2*degree) length
    · intro v
      rw [outDegree]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨div_le_self (by positivity) (by norm_num), le_rfl⟩
    · intro i
      rw [outLengths]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
  refine ⟨out,injective,fun i => ⟨outSimple i,outLengths i⟩,free,?_,outDegree,caps⟩
  simp [outLengths]

/-- A regular incidence family can double the row budget, the vertex
degree and the total mass while keeping its row length and full-three exclusion. -/
theorem regular_full_three_rows_in_both_orientations {n p length degree : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) 3 ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out :=
  regular_rows_in_both_orientations rows simple long lengths degrees pair
    (bothRowOrientations_full_three simple pair triangle)

/-- High incidence girth preserves the cutoff when regular rows are used in both orientations. -/
theorem regular_full_rows_in_both_orientations_of_incidence_girth {n p length degree cutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (four : (4 : ℕ∞) < (pathIncidenceGraph rows).egirth)
    (girth : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph rows).egirth) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) cutoff ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out := by
  have pair : IncidencePairUnique (fun i v => v ∈ rows i) := by
    intro a b x y xy ax ay bx by_
    by_contra! different
    exact xy (pathIncidenceGraph_unique_intersections_of_egirth four different ax bx ay by_)
  exact regular_rows_in_both_orientations rows simple long lengths degrees pair
    (bothRowOrientations_full_of_incidence_girth simple girth)

/-- At any finite cutoff and width at least two, a regular full-free family
can have exactly twice as many rows as vertices and twice the degree as length. -/
theorem exists_regular_fullFree_rectangular_family_from_both_orientations
    (width cutoff : ℕ) (large : 2 ≤ width) :
    ∃ n : ℕ, 0 < n ∧ Nat.factorial width ≤ n ∧
      ∃ rows : Fin (2*n) → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = width) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = 2*n*width ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 2*width) ∧
      listOutputAverageCaps rows := by
  obtain ⟨n,nPos,big,seed,_,valid,_,lengths,degrees,girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth width cutoff large
  have four : (4 : ℕ∞) < (pathIncidenceGraph seed).egirth :=
    (show (4 : ℕ∞) ≤ ((2*cutoff+4 : ℕ) : ℕ∞) by exact_mod_cast (show 4 ≤ 2*cutoff+4 by omega)).trans_lt girth
  have girth' : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph seed).egirth :=
    (show ((2*cutoff : ℕ) : ℕ∞) ≤ ((2*cutoff+4 : ℕ) : ℕ∞) by
      exact_mod_cast (show 2*cutoff ≤ 2*cutoff+4 by omega)).trans_lt girth
  obtain ⟨rows,distinct,outValid,free,mass,outDegree,caps⟩ :=
    regular_full_rows_in_both_orientations_of_incidence_girth seed (fun i => (valid i).2)
      large lengths degrees four girth'
  exact ⟨n,nPos,big,rows,distinct,fun i => ⟨List.length_pos_iff.mp
    ((outValid i).2.symm ▸ (by omega : 0 < width)),(outValid i).1,(outValid i).2⟩,
    free,mass,outDegree,caps⟩

end OnlineReachabilityPreservers
