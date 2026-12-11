import OnlineReachabilityPreservers.ShortIncidenceSaturation
import Mathlib.Data.List.InsertIdx

/-! Exact insertion constraints for bridge-free ordered rows. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- A single additional comparison would witness a prohibited bridge. -/
def forbiddenAddedComparison {I V : Type*} [LinearOrder I] [DecidableEq V]
    (half : Bool) (k : ℕ) (rows : I → List V) (i : I) (u v : V) : Prop :=
  ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (fun j x y => Before rows j x y ∨ (j=i ∧ x=u ∧ y=v)) d,
    half=false ∨ b.arc (Fin.last d)<b.river

private theorem localOrderAdmissible_iff_no_violating_bridge {I V : Type*} [LinearOrder I] [DecidableEq V]
    (half : Bool) (k : ℕ) (rows : I → List V) :
    localOrderAdmissible half k rows ↔
      ¬ ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, half=false ∨ b.arc (Fin.last d)<b.river := by
  constructor
  · intro free ⟨d,fits,bridge,mode⟩
    cases half
    · exact (free fits).false bridge
    · exact free fits bridge (by simpa using mode)
  · intro noBridge
    cases half
    · exact fun d fits => ⟨fun b => noBridge ⟨d,fits,b,Or.inl rfl⟩⟩
    · exact fun d fits b earlier => noBridge ⟨d,fits,b,Or.inr earlier⟩

/-- A single-row replacement is admissible exactly when every comparison
in the replacement row is individually permitted. -/
theorem localOrderAdmissible_single_row_replacement_iff {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows updated : I → List V} {half : Bool} {k : ℕ} (i : I)
    (free : localOrderAdmissible half k rows) (outside : ∀ j, j≠i → updated j = rows j) :
    localOrderAdmissible half k updated ↔
      ∀ u v, Before updated i u v → ¬ forbiddenAddedComparison half k rows i u v := by
  rw [localOrderAdmissible_iff_no_violating_bridge half k updated]
  constructor
  · intro safe u v step ⟨d,fit,bridge,mode⟩
    have noOriginal := (localOrderAdmissible_iff_no_violating_bridge half k rows).mp free
    have oldOff {r a b} (different : r ≠ i)
        (comparison : Before rows r a b ∨ (r=i ∧ a=u ∧ b=v)) : Before rows r a b := by
      exact comparison.resolve_right (fun new => different new.1)
    have updatedOff {r a b} (different : r ≠ i) (comparison : Before rows r a b) : Before updated r a b := by
      simpa only [SourceAudit.BeforeIn,outside r different] using comparison
    have river : Before updated bridge.river (bridge.vertex 0) (bridge.vertex (Fin.last (d+1))) := by
      rcases bridge.riverStep with old | ⟨which,left,right⟩
      · by_cases owner : bridge.river=i
        · let original : Bridge (Before rows) d := { bridge with
            riverStep := old
            arcStep := fun a => oldOff (fun eq => bridge.river_ne_arc a (owner.trans eq.symm)) (bridge.arcStep a) }
          exact (noOriginal ⟨d,fit,original,mode⟩).elim
        · exact updatedOff owner old
      · rw [which,left,right]
        exact step
    have arcs (a) : Before updated (bridge.arc a) (bridge.vertex a.castSucc) (bridge.vertex a.succ) := by
      rcases bridge.arcStep a with old | ⟨which,left,right⟩
      · by_cases owner : bridge.arc a=i
        · let original : Bridge (Before rows) d := { bridge with
            riverStep := oldOff (fun eq => bridge.river_ne_arc a (eq.trans owner.symm)) bridge.riverStep
            arcStep := fun j => by
              by_cases same : j=a
              · subst j
                exact old
              · exact oldOff (fun eq => same (bridge.distinctArcs (eq.trans owner.symm))) (bridge.arcStep j) }
          exact (noOriginal ⟨d,fit,original,mode⟩).elim
        · exact updatedOff owner old
      · rw [which,left,right]
        exact step
    let actual : Bridge (Before updated) d := {bridge with riverStep := river, arcStep := arcs}
    exact safe ⟨d,fit,actual,mode⟩
  · intro safe ⟨d,fit,b,mode⟩
    have other {j u v} (different : j≠i) (step : Before updated j u v) : Before rows j u v := by
      simpa only [SourceAudit.BeforeIn,outside j different] using step
    by_cases river : b.river=i
    · have extRiver : Before updated i (b.vertex 0) (b.vertex (Fin.last (d+1))) := river ▸ b.riverStep
      let exactBridge : Bridge (fun j x y => Before rows j x y ∨
          (j=i ∧ x=b.vertex 0 ∧ y=b.vertex (Fin.last (d+1)))) d := { b with
        riverStep := Or.inr ⟨river,rfl,rfl⟩
        arcStep := fun a => Or.inl (other (fun equal => b.river_ne_arc a (river.trans equal.symm)) (b.arcStep a)) }
      exact safe _ _ extRiver ⟨d,fit,exactBridge,mode⟩
    by_cases arc : ∃ a, b.arc a=i
    · obtain ⟨a,hit⟩ := arc
      have extArc : Before updated i (b.vertex a.castSucc) (b.vertex a.succ) := hit ▸ b.arcStep a
      let exactBridge : Bridge (fun j x y => Before rows j x y ∨
          (j=i ∧ x=b.vertex a.castSucc ∧ y=b.vertex a.succ)) d := { b with
        riverStep := Or.inl (other river b.riverStep)
        arcStep := fun j => by
          by_cases equal : j = a
          · subst j
            exact Or.inr ⟨hit,rfl,rfl⟩
          · exact Or.inl (other (fun h => equal (b.distinctArcs (h.trans hit.symm))) (b.arcStep j)) }
      exact safe _ _ extArc ⟨d,fit,exactBridge,mode⟩
    let old : Bridge (Before rows) d := { b with
      riverStep := other river b.riverStep
      arcStep := fun j => other (fun h => arc ⟨j,h⟩) (b.arcStep j) }
    exact (localOrderAdmissible_iff_no_violating_bridge half k rows).mp free ⟨d,fit,old,mode⟩

/-- To check a change to one row that preserves its previous comparisons,
it is enough to test its new comparisons individually. -/
theorem localOrderAdmissible_iff_no_forbidden_comparison {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows updated : I → List V} {half : Bool} {k : ℕ} (i : I)
    (free : localOrderAdmissible half k rows) (outside : ∀ j, j≠i → updated j = rows j)
    (retained : ∀ {j u v}, Before rows j u v → Before updated j u v) :
    localOrderAdmissible half k updated ↔
      ∀ u v, Before updated i u v → ¬ forbiddenAddedComparison half k rows i u v := by
  constructor
  · intro safe u v step ⟨d,fit,bridge,mode⟩
    let actual := bridge.mapPaths id Function.injective_id (after := Before updated) (fun r a b h => by
      rcases h with old | ⟨rfl,rfl,rfl⟩
      · exact retained old
      · exact step)
    exact (localOrderAdmissible_iff_no_violating_bridge half k updated).mp safe ⟨d,fit,actual,mode⟩
  · exact (localOrderAdmissible_single_row_replacement_iff i free outside).mpr

/-- Insert a missing vertex at a specified position of a single row. -/
def insertIncidenceAt {I V : Type*} [DecidableEq I] (rows : I → List V)
    (i : I) (x : V) (position : ℕ) : I → List V :=
  Function.update rows i ((rows i).insertIdx position x)

private theorem insertIncidenceAt_simple {I V : Type*} [DecidableEq I]
    {rows : I → List V} {i : I} {x : V} {t : ℕ} (simple : ∀ r, (rows r).Nodup)
    (missing : x ∉ rows i) (fit : t ≤ (rows i).length) : ∀ r, (insertIncidenceAt rows i x t r).Nodup := by
  intro r
  by_cases same : r=i
  · subst r
    simpa only [insertIncidenceAt,Function.update_self] using
      (List.perm_insertIdx x (rows i) fit).nodup_iff.mpr (List.nodup_cons.mpr ⟨missing,simple i⟩)
  · simpa only [insertIncidenceAt,Function.update_of_ne same] using simple r

private theorem insertIncidenceAt_old_comparison {I V : Type*} [DecidableEq I] [DecidableEq V]
    {rows : I → List V} {i : I} {x : V} {t : ℕ} (simple : ∀ r, (rows r).Nodup)
    (missing : x ∉ rows i) (fit : t ≤ (rows i).length) {j u v} (step : Before rows j u v) :
    Before (insertIncidenceAt rows i x t) j u v := by
  have sub : List.Sublist (rows j) (insertIncidenceAt rows i x t j) := by
    by_cases same : j=i
    · subst j
      simpa only [insertIncidenceAt,Function.update_self] using List.sublist_insertIdx (rows i) t x
    · simpa only [insertIncidenceAt,Function.update_of_ne same] using List.Sublist.refl (rows j)
  exact listBefore_of_sublist (insertIncidenceAt_simple simple missing fit j) sub step

private theorem insertIdx_ranks {V : Type*} [DecidableEq V] {row : List V} {x : V} {t : ℕ}
    (simple : row.Nodup) (missing : x ∉ row) (fit : t ≤ row.length) :
    (row.insertIdx t x).idxOf x = t ∧
      ∀ y ∈ row, (row.insertIdx t x).idxOf y = if row.idxOf y<t then row.idxOf y else row.idxOf y+1 := by
  have insertedSimple := (List.perm_insertIdx x row fit).nodup_iff.mpr (List.nodup_cons.mpr ⟨missing,simple⟩)
  have length := List.length_insertIdx_of_le_length fit x
  have atX : t < (row.insertIdx t x).length := by omega
  have xHere := List.getElem_insertIdx_self atX
  refine ⟨(congrArg (row.insertIdx t x).idxOf xHere).symm.trans (insertedSimple.idxOf_getElem t atX),?_⟩
  intro y on
  have oldFit := List.idxOf_lt_length_of_mem on
  have original : row[row.idxOf y] = y := List.getElem_idxOf oldFit
  by_cases early : row.idxOf y<t
  · have index : row.idxOf y < (row.insertIdx t x).length := by omega
    have here : (row.insertIdx t x)[row.idxOf y] = y := (List.getElem_insertIdx_of_lt early index).trans original
    rw [ite_eq_left early]
    exact (congrArg (row.insertIdx t x).idxOf here).symm.trans (insertedSimple.idxOf_getElem _ index)
  · have index : row.idxOf y+1 < (row.insertIdx t x).length := by omega
    have here : (row.insertIdx t x)[row.idxOf y+1] = y := by
      simpa only [Nat.add_sub_cancel,original] using List.getElem_insertIdx_of_gt (by omega) index
    rw [ite_eq_right early]
    exact (congrArg (row.insertIdx t x).idxOf here).symm.trans (insertedSimple.idxOf_getElem _ index)

private theorem insertion_comparison_iff {I V : Type*} [DecidableEq I] [DecidableEq V]
    {rows : I → List V} {i : I} {x : V} {t : ℕ} (simple : ∀ r, (rows r).Nodup)
    (missing : x ∉ rows i) (fit : t ≤ (rows i).length) (u v : V) :
    Before (insertIncidenceAt rows i x t) i u v ↔ Before rows i u v ∨
      (u=x ∧ v∈rows i ∧ t ≤ (rows i).idxOf v) ∨
      (v=x ∧ u∈rows i ∧ (rows i).idxOf u < t) := by
  let extended := (rows i).insertIdx t x
  obtain ⟨atX,rank⟩ := insertIdx_ranks (simple i) missing fit
  have member (y) : y ∈ extended ↔ y=x ∨ y∈rows i := List.mem_insertIdx fit
  have beforePair {y} (on : y∈rows i) :
      (extended.idxOf x < extended.idxOf y ↔ t ≤ (rows i).idxOf y) ∧
      (extended.idxOf y < extended.idxOf x ↔ (rows i).idxOf y < t) := by
    rw [atX,rank y on]
    split <;> omega
  have changed : insertIncidenceAt rows i x t i = extended := Function.update_self _ _ _
  constructor
  · intro step
    have xu : u=x ∨ u∈rows i := (member u).mp (changed ▸ step.1)
    have xv : v=x ∨ v∈rows i := (member v).mp (changed ▸ step.2.1)
    rcases xu with rfl | uon <;> rcases xv with rfl | von
    · exact (listBefore_ne step rfl).elim
    · exact Or.inr (Or.inl ⟨rfl,von,(beforePair von).1.mp (changed ▸ step.2.2)⟩)
    · exact Or.inr (Or.inr ⟨rfl,uon,(beforePair uon).2.mp (changed ▸ step.2.2)⟩)
    · rcases listBefore_total uon von (listBefore_ne step) with native | back
      · exact Or.inl native
      · exact (step.2.2.asymm (insertIncidenceAt_old_comparison simple missing fit back).2.2).elim
  · rintro (old | ⟨rfl,von,side⟩ | ⟨rfl,uon,side⟩)
    · exact insertIncidenceAt_old_comparison simple missing fit old
    · exact ⟨changed.symm ▸ (member _).mpr (Or.inl rfl), changed.symm ▸ (member v).mpr (Or.inr von),
        changed.symm ▸ (beforePair von).1.mpr side⟩
    · exact ⟨changed.symm ▸ (member u).mpr (Or.inr uon), changed.symm ▸ (member _).mpr (Or.inl rfl),
        changed.symm ▸ (beforePair uon).2.mpr side⟩

/-- All legal insertion positions are the intersection of the rank bounds
from the individually forbidden comparisons. -/
theorem localOrderAdmissible_insertIncidenceAt_iff {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {x : V} {t : ℕ}
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (missing : x ∉ rows i) (fit : t ≤ (rows i).length) :
    localOrderAdmissible half k (insertIncidenceAt rows i x t) ↔
      (∀ u ∈ rows i, forbiddenAddedComparison half k rows i x u → (rows i).idxOf u < t) ∧
      (∀ v ∈ rows i, forbiddenAddedComparison half k rows i v x → t ≤ (rows i).idxOf v) := by
  have outside (j : I) (ne : j≠i) : insertIncidenceAt rows i x t j = rows j :=
    Function.update_of_ne ne _ _
  rw [localOrderAdmissible_iff_no_forbidden_comparison i free outside
    (fun step => insertIncidenceAt_old_comparison simple missing fit step)]
  constructor
  · intro admissible
    refine ⟨?_,?_⟩
    · intro u on forbidden
      by_contra! lower
      exact admissible _ _ ((insertion_comparison_iff simple missing fit _ _).mpr (Or.inr (Or.inl ⟨rfl,on,lower⟩))) forbidden
    · intro v on forbidden
      by_contra! upper
      exact admissible _ _ ((insertion_comparison_iff simple missing fit _ _).mpr (Or.inr (Or.inr ⟨rfl,on,upper⟩))) forbidden
  · intro ⟨lower,upper⟩ u v step bad
    rcases (insertion_comparison_iff simple missing fit _ _).mp step with old | ⟨rfl,on,side⟩ | ⟨rfl,on,side⟩
    · exact (localOrderAdmissible_iff_no_forbidden_comparison i free (fun _ _ => rfl) (fun step => step)).mp free _ _ old bad
    · exact (lower v on bad).not_ge side
    · exact side.not_ge (upper u on bad)

open Finset in
/-- An insertion is possible exactly when the required predecessors all
precede the required successors in the original row. -/
theorem exists_admissible_insertion_iff {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {x : V}
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows) (missing : x ∉ rows i) :
    (∃ t ≤ (rows i).length, localOrderAdmissible half k (insertIncidenceAt rows i x t)) ↔
      ∀ u ∈ rows i, ∀ v ∈ rows i,
        forbiddenAddedComparison half k rows i x u → forbiddenAddedComparison half k rows i v x →
        Before rows i u v := by
  classical
  constructor
  · rintro ⟨t,fit,legal⟩ u hu v hv before after
    obtain ⟨lower,upper⟩ := (localOrderAdmissible_insertIncidenceAt_iff simple free missing fit).mp legal
    exact ⟨hu,hv,(lower u hu before).trans_le (upper v hv after)⟩
  · intro ordered
    let forced := (rows i).toFinset.filter fun u => forbiddenAddedComparison half k rows i x u
    let t := forced.sup (fun u => (rows i).idxOf u+1)
    have labels (u) (on : u∈forced) : u∈rows i ∧ forbiddenAddedComparison half k rows i x u := by
      simpa only [forced,Finset.mem_filter,List.mem_toFinset] using on
    have fit : t ≤ (rows i).length := Finset.sup_le (fun u on => List.idxOf_lt_length_of_mem (labels u on).1)
    refine ⟨t,fit,(localOrderAdmissible_insertIncidenceAt_iff simple free missing fit).mpr ⟨?_,?_⟩⟩
    · intro u on bad
      have selected : u ∈ forced := by simpa only [forced,Finset.mem_filter,List.mem_toFinset] using And.intro on bad
      exact Finset.le_sup (f := fun y => (rows i).idxOf y+1) selected
    · intro v on bad
      exact Finset.sup_le (fun u hu => (ordered u (labels u hu).1 v on (labels u hu).2 bad).2.2)

private theorem insertion_overlap_of_no_admissible_position {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {x : V}
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows) (missing : x ∉ rows i)
    (noPosition : ¬ ∃ t ≤ (rows i).length, localOrderAdmissible half k (insertIncidenceAt rows i x t)) :
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k rows i x u ∧
      forbiddenAddedComparison half k rows i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  rw [exists_admissible_insertion_iff simple free missing] at noPosition
  push Not at noPosition
  obtain ⟨u,hu,v,hv,first,last,notBefore⟩ := noPosition
  exact ⟨u,hu,v,hv,first,last,le_of_not_gt (fun early => notBefore ⟨hu,hv,early⟩)⟩

open Finset in
private theorem insertIncidenceAt_mass {n p : ℕ} (rows : Fin p → List (Fin n))
    (i : Fin p) (x : Fin n) {t : ℕ} (fit : t ≤ (rows i).length) :
    ∑ j, (insertIncidenceAt rows i x t j).length = (∑ j, (rows j).length)+1 := by
  apply sum_row_lengths_of_single_increment i (fun j h => Function.update_of_ne h _ _)
  rw [insertIncidenceAt,Function.update_self,List.length_insertIdx_of_le_length fit]

open Finset in
/-- An indexed maximum has two conflicting insertion constraints for every
missing incidence. Their ranks explain why no insertion slot is legal. -/
theorem indexed_maximum_conflicting_insertions {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup)
    (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length)
    (i : Fin p) (x : Fin n) (missing : x ∉ rows i) :
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k rows i x u ∧
      forbiddenAddedComparison half k rows i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  apply insertion_overlap_of_no_admissible_position simple free missing
  rintro ⟨t,fit,legal⟩
  have maximal := maximum _ (insertIncidenceAt_simple simple missing fit) legal
  rw [insertIncidenceAt_mass rows i x fit] at maximal
  omega

private theorem distinct_nonempty_insertIncidenceAt {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} {i : Fin p} {x : Fin n} {t : ℕ}
    (simple : ∀ j, (rows j).Nodup) (nonempty : ∀ j, rows j ≠ []) (distinct : Function.Injective rows)
    (two : 2 ≤ k) (missing : x ∉ rows i) (fit : t ≤ (rows i).length)
    (legal : localOrderAdmissible half k (insertIncidenceAt rows i x t)) :
    (∀ j, insertIncidenceAt rows i x t j ≠ []) ∧ Function.Injective (insertIncidenceAt rows i x t) := by
  let updated := insertIncidenceAt rows i x t
  have rowLong : 2 ≤ (updated i).length := by
    have positive := List.length_pos_of_ne_nil (nonempty i)
    change 2 ≤ (insertIncidenceAt rows i x t i).length
    rw [insertIncidenceAt,Function.update_self,List.length_insertIdx_of_le_length fit]
    omega
  have unchanged {j} (other : j≠i) : updated j = rows j := Function.update_of_ne other _ _
  have simpleUpdated (j : Fin p) : (updated j).Nodup := insertIncidenceAt_simple simple missing fit j
  have halfFree : HalfBridgeFree (Before updated) k := by
    cases half
    · exact BridgeFree.halfFree legal
    · exact legal
  refine ⟨?_,distinct_of_single_row_change i distinct (fun _ => unchanged) (simpleUpdated i) rowLong two halfFree⟩
  intro j nil
  by_cases eq : j=i
  · subst j
    change updated i = [] at nil
    simp [nil] at rowLong
  · exact nonempty j ((unchanged eq).symm.trans nil)

open Finset in
/-- At a distinct nonempty maximum the same two conflicting comparisons
exist. Size-two exclusion keeps any legal enlarged row distinct. -/
theorem literal_maximum_conflicting_insertions {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (nonempty : ∀ j, rows j ≠ [])
    (distinct : Function.Injective rows) (two : 2 ≤ k) (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → (∀ j, other j ≠ []) →
      Function.Injective other → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length)
    (i : Fin p) (x : Fin n) (missing : x ∉ rows i) :
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k rows i x u ∧
      forbiddenAddedComparison half k rows i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  apply insertion_overlap_of_no_admissible_position simple free missing
  rintro ⟨t,fit,legal⟩
  obtain ⟨nonemptyUpdated,distinctUpdated⟩ := distinct_nonempty_insertIncidenceAt simple nonempty distinct two missing fit legal
  have maximal := maximum _ (insertIncidenceAt_simple simple missing fit) nonemptyUpdated distinctUpdated legal
  rw [insertIncidenceAt_mass rows i x fit] at maximal
  omega


private theorem row_change_length_le_of_mass_le {n p : ℕ} {rows updated : Fin p → List (Fin n)}
    (i : Fin p) (same : ∀ j, j≠i → updated j=rows j)
    (mass : ∑ j, (updated j).length ≤ ∑ j, (rows j).length) : (updated i).length ≤ (rows i).length := by
  have old := Finset.sum_erase_add Finset.univ (fun j => (rows j).length) (Finset.mem_univ i)
  have new := Finset.sum_erase_add Finset.univ (fun j => (updated j).length) (Finset.mem_univ i)
  have balance : ∑ j ∈ Finset.univ.erase i, (updated j).length =
      ∑ j ∈ Finset.univ.erase i, (rows j).length := by
    apply Finset.sum_congr rfl
    intro j inside
    rw [same j (Finset.mem_erase.mp inside).1]
  rw [balance] at new
  omega

/-- Each row at an indexed maximum is longest among simple replacements
whose ordered comparisons are all individually permitted. -/
theorem indexed_maximum_row_longest_of_permitted_comparisons {n p k : ℕ} {half : Bool}
    {rows updated : Fin p → List (Fin n)} (i : Fin p) (free : localOrderAdmissible half k rows)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length)
    (same : ∀ j, j≠i → updated j=rows j) (simple : ∀ j, (updated j).Nodup)
    (permitted : ∀ u v, Before updated i u v → ¬ forbiddenAddedComparison half k rows i u v) :
    (updated i).length ≤ (rows i).length :=
  row_change_length_le_of_mass_le i same (maximum updated simple
    ((localOrderAdmissible_single_row_replacement_iff i free same).mpr permitted))

/-- The exact literal maximum obeys the same longest-row property at
cutoff at least two, since a longer valid replacement is distinct. -/
theorem literal_maximum_row_longest_of_permitted_comparisons {n p k : ℕ} {half : Bool}
    {rows updated : Fin p → List (Fin n)} (i : Fin p) (free : localOrderAdmissible half k rows)
    (nonempty : ∀ j, rows j ≠ []) (distinct : Function.Injective rows) (two : 2 ≤ k)
    (maximum : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → (∀ j, other j ≠ []) →
      Function.Injective other → localOrderAdmissible half k other →
      (∑ j, (other j).length) ≤ ∑ j, (rows j).length)
    (same : ∀ j, j≠i → updated j=rows j) (simple : ∀ j, (updated j).Nodup)
    (permitted : ∀ u v, Before updated i u v → ¬ forbiddenAddedComparison half k rows i u v) :
    (updated i).length ≤ (rows i).length := by
  by_contra! longer
  have legal := (localOrderAdmissible_single_row_replacement_iff i free same).mpr permitted
  have halfFree : HalfBridgeFree (Before updated) k := by
    cases half
    · exact BridgeFree.halfFree legal
    · exact legal
  have positive := List.length_pos_of_ne_nil (nonempty i)
  have long : 2 ≤ (updated i).length := by omega
  have distinctUpdated := distinct_of_single_row_change i distinct same (simple i) long two halfFree
  have nonemptyUpdated (j : Fin p) : updated j ≠ [] := by
    by_cases eq : j=i
    · subst j
      exact List.length_pos_iff.mp (by omega)
    · exact fun nil => nonempty j ((same j eq).symm.trans nil)
  exact longer.not_ge (row_change_length_le_of_mass_le i same
    (maximum updated simple nonemptyUpdated distinctUpdated legal))

end OnlineReachabilityPreservers
