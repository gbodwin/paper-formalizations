import Mathlib.Data.Fintype.Perm
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! Finite bipartite incidence graphs with prescribed row length and vertex degree. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private abbrev RectangularRow (degree width radius : ℕ) :=
  Fin degree × ReducedWordGroup (degree*width) radius

private abbrev RectangularVertex (degree width radius : ℕ) :=
  Fin width × ReducedWordGroup (degree*width) radius

/-- For each pair of a row label and a vertex label, use its own
involution on the finite group. -/
def reducedWordBipartiteSupport {degree width radius : ℕ}
    (row : RectangularRow degree width radius) : List (RectangularVertex degree width radius) :=
  List.ofFn fun j => (j,reducedWordPermutation (finProdFinEquiv (row.1,j))*row.2)

private theorem mem_reducedWordBipartiteSupport {degree width radius : ℕ}
    {row : RectangularRow degree width radius} {v : RectangularVertex degree width radius} :
    v∈reducedWordBipartiteSupport row ↔ reducedWordPermutation (finProdFinEquiv (row.1,v.1))*row.2=v.2 := by
  constructor
  · intro member
    obtain ⟨j,equal⟩ := List.mem_ofFn.mp member
    have first : j=v.1 := congrArg Prod.fst equal
    simpa only [first] using congrArg Prod.snd equal
  · intro image
    exact List.mem_ofFn.mpr ⟨v.1,Prod.ext rfl image⟩

private abbrev RectangularDomain (degree width radius : ℕ) :=
  RectangularRow degree width radius ⊕ RectangularVertex degree width radius

private abbrev rectangularGraph (degree width radius : ℕ) : SimpleGraph (RectangularDomain degree width radius) :=
  pathIncidenceGraph reducedWordBipartiteSupport

private def rectangularPosition {degree width radius : ℕ} :
    RectangularDomain degree width radius → ReducedWordGroup (degree*width) radius :=
  Sum.elim Prod.snd Prod.snd

private def rectangularEdgeColor {degree width radius : ℕ} {a b : RectangularDomain degree width radius}
    (step : (rectangularGraph degree width radius).Adj a b) : Fin (degree*width) := by
  cases a with
  | inl row =>
    cases b with
    | inl _ => exact step.elim
    | inr v => exact finProdFinEquiv (row.1,v.1)
  | inr v =>
    cases b with
    | inl row => exact finProdFinEquiv (row.1,v.1)
    | inr _ => exact step.elim

private theorem rectangularEdgeColor_effect {degree width radius : ℕ} {a b : RectangularDomain degree width radius}
    (step : (rectangularGraph degree width radius).Adj a b) :
    rectangularPosition a=reducedWordPermutation (rectangularEdgeColor step)*rectangularPosition b := by
  cases a with
  | inl row =>
    cases b with
    | inl _ => exact step.elim
    | inr v =>
      have image := mem_reducedWordBipartiteSupport.mp step
      change row.2=reducedWordPermutation (finProdFinEquiv (row.1,v.1))*v.2
      rw [← image,← mul_assoc,reducedWordPermutation_square,one_mul]
  | inr v =>
    cases b with
    | inr _ => exact step.elim
    | inl row => exact (mem_reducedWordBipartiteSupport.mp step).symm

private theorem rectangularEdgeColor_backtrack {degree width radius : ℕ} {a b c : RectangularDomain degree width radius}
    (first : (rectangularGraph degree width radius).Adj a b)
    (second : (rectangularGraph degree width radius).Adj b c)
    (same : rectangularEdgeColor first=rectangularEdgeColor second) : a=c := by
  have value : rectangularPosition a=rectangularPosition c := calc
    _ = reducedWordPermutation (rectangularEdgeColor first)*rectangularPosition b := rectangularEdgeColor_effect first
    _ = (reducedWordPermutation (rectangularEdgeColor second)*reducedWordPermutation (rectangularEdgeColor second))*
        rectangularPosition c := by rw [same,mul_assoc,← rectangularEdgeColor_effect second]
    _ = _ := by rw [reducedWordPermutation_square,one_mul]
  cases a with
  | inl row =>
    cases b with
    | inl _ => exact first.elim
    | inr v =>
      cases c with
      | inr _ => exact second.elim
      | inl other =>
        have labels := finProdFinEquiv.injective
          (show finProdFinEquiv (row.1,v.1)=finProdFinEquiv (other.1,v.1) from same)
        have firstLabel : row.1=other.1 := congrArg (fun pair : Fin degree × Fin width => pair.1) labels
        exact congrArg Sum.inl (Prod.ext firstLabel value)
  | inr v =>
    cases b with
    | inr _ => exact first.elim
    | inl row =>
      cases c with
      | inl _ => exact second.elim
      | inr other =>
        have labels := finProdFinEquiv.injective
          (show finProdFinEquiv (row.1,v.1)=finProdFinEquiv (row.1,other.1) from same)
        have firstLabel : v.1=other.1 := congrArg (fun pair : Fin degree × Fin width => pair.2) labels
        exact congrArg Sum.inr (Prod.ext firstLabel value)

/-- The rectangular incidence graph excludes cycles up to the chosen
radius, even when the two types have different degrees. -/
theorem reducedWordBipartiteSupport_egirth (degree width radius : ℕ) :
    (radius:ℕ∞)<(pathIncidenceGraph (reducedWordBipartiteSupport (degree := degree) (width := width) (radius := radius))).egirth :=
  reducedWordColoredGraph_egirth (@rectangularPosition degree width radius) (fun {_ _} step => rectangularEdgeColor step)
    (fun {_ _} step => rectangularEdgeColor_effect step) (fun {_ _ _} first second => rectangularEdgeColor_backtrack first second)

private theorem reducedWordBipartiteSupport_nodup {degree width radius : ℕ}
    (row : RectangularRow degree width radius) : (reducedWordBipartiteSupport row).Nodup := by
  unfold reducedWordBipartiteSupport
  exact List.nodup_ofFn.mpr (fun _ _ equal => congrArg Prod.fst equal)

private theorem reducedWordBipartiteSupport_degree {degree width radius : ℕ}
    [Fintype (ReducedWordGroup (degree*width) radius)] [DecidableEq (ReducedWordGroup (degree*width) radius)]
    (v : RectangularVertex degree width radius) :
    (occurrences (fun r : RectangularRow degree width radius => (reducedWordBipartiteSupport r).toFinset) v).card=degree := by
  let previous : Fin degree ↪ RectangularRow degree width radius :=
    ⟨fun i => (i,reducedWordPermutation (finProdFinEquiv (i,v.1))*v.2),fun _ _ same => congrArg Prod.fst same⟩
  have rows : occurrences (fun r : RectangularRow degree width radius => (reducedWordBipartiteSupport r).toFinset) v=
      (univ : Finset (Fin degree)).map previous := by
    ext row
    simp only [mem_occurrences,List.mem_toFinset,mem_reducedWordBipartiteSupport,mem_map,mem_univ,true_and]
    constructor
    · intro image
      exact ⟨row.1,Prod.ext rfl (by
        change reducedWordPermutation (finProdFinEquiv (row.1,v.1))*v.2=row.2
        rw [← image,← mul_assoc,reducedWordPermutation_square,one_mul])⟩
    · rintro ⟨i,rfl⟩
      change reducedWordPermutation (finProdFinEquiv (i,v.1))*
        (reducedWordPermutation (finProdFinEquiv (i,v.1))*v.2)=v.2
      rw [← mul_assoc,reducedWordPermutation_square,one_mul]
  rw [rows,card_map,card_univ,Fintype.card_fin]

/-- A finite full-bridge-free family can have prescribed common row
length and prescribed common vertex degree. Its row and vertex
counts are the degree and length times the same positive multiplier. -/
theorem exists_biregular_fullFree_path_family (degree width cutoff : ℕ) (large : 2≤width) :
    ∃ multiplier : ℕ, 0<multiplier ∧
      ∃ paths : Fin (degree*multiplier) → List (Fin (width*multiplier)),
        Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
        BridgeFree (Before paths) cutoff ∧ (∀ i, (paths i).length=width) ∧
        ∀ v, (occurrences (fun i => (paths i).toFinset) v).card=degree := by
  classical
  let radius := 2*cutoff+4
  let P := ReducedWordGroup (degree*width) radius
  let _ : Fintype (ReducedWordBall (degree*width) radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (degree*width) radius)))
  let multiplier := Fintype.card P
  have positive : 0<multiplier := Fintype.card_pos_iff.mpr ⟨1⟩
  let R := RectangularRow degree width radius
  let V := RectangularVertex degree width radius
  let rowNames : R ≃ Fin (degree*multiplier) := Fintype.equivFinOfCardEq (by simp [R,RectangularRow,P,multiplier])
  let vertexNames : V ≃ Fin (width*multiplier) := Fintype.equivFinOfCardEq (by simp [V,RectangularVertex,P,multiplier])
  let support : R → List V := reducedWordBipartiteSupport
  let paths (i : Fin (degree*multiplier)) : List (Fin (width*multiplier)) := (support (rowNames.symm i)).map vertexNames
  have sameGraph : (pathIncidenceGraph paths) ≃g (pathIncidenceGraph support) :=
    { toEquiv := Equiv.sumCongr rowNames.symm vertexNames.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [pathIncidenceGraph,paths,List.mem_map]
        all_goals
          constructor
          · intro on
            exact ⟨_,on,vertexNames.apply_symm_apply _⟩
          · rintro ⟨v,on,image⟩
            exact (show v=_ by simpa only [Equiv.symm_apply_apply] using congrArg vertexNames.symm image) ▸ on }
  have girth : (radius:ℕ∞)<(pathIncidenceGraph paths).egirth := by
    rw [sameGraph.egirth_eq]
    exact reducedWordBipartiteSupport_egirth degree width radius
  have atLeastFour : (4:ℕ∞)<(pathIncidenceGraph paths).egirth :=
    (show (4:ℕ∞)≤(radius:ℕ∞) by exact_mod_cast (show 4≤radius by dsimp [radius]; omega)).trans_lt girth
  have enough : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph paths).egirth :=
    (show ((2*cutoff:ℕ):ℕ∞)≤(radius:ℕ∞) by exact_mod_cast (show 2*cutoff≤radius by dsimp [radius]; omega)).trans_lt girth
  have free : BridgeFree (Before paths) cutoff := by
    intro d size
    exact ⟨fun bridge => bridge.river_ne_arc 0
      ((bridge.owners_eq_river_of_egirth id (fun {_ _} on => on) size enough 0).symm)⟩
  have length (i : Fin (degree*multiplier)) : (paths i).length=width := by
    simp [paths,support,reducedWordBipartiteSupport]
  let point (i : Fin (degree*multiplier)) (j : Fin width) : Fin (width*multiplier) :=
    let row := rowNames.symm i
    vertexNames (j,reducedWordPermutation (finProdFinEquiv (row.1,j))*row.2)
  have pointOn (i : Fin (degree*multiplier)) (j : Fin width) : point i j∈paths i :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  have distinct : Function.Injective paths := by
    intro i j same
    by_contra! different
    let left : Fin width := ⟨0,by omega⟩
    let right : Fin width := ⟨1,by omega⟩
    have onLeft := pointOn i left
    have onRight := pointOn i right
    have equal := pathIncidenceGraph_unique_intersections_of_egirth atLeastFour different
      onLeft (same ▸ onLeft) onRight (same ▸ onRight)
    have tag : left=right := congrArg Prod.fst (vertexNames.injective equal)
    have impossible := congrArg Fin.val tag
    simp [left,right] at impossible
  have valid (i : Fin (degree*multiplier)) : paths i≠[] ∧ (paths i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [length]; omega),
      (reducedWordBipartiteSupport_nodup (rowNames.symm i)).map vertexNames.injective⟩
  have present (i : Fin (degree*multiplier)) (v : Fin (width*multiplier)) :
      v∈paths i ↔ vertexNames.symm v∈support (rowNames.symm i) := by
    constructor
    · intro on
      obtain ⟨x,onRow,eq⟩ := List.mem_map.mp on
      have image : x=vertexNames.symm v := by simpa only [Equiv.symm_apply_apply] using congrArg vertexNames.symm eq
      rwa [← image]
    · exact fun on => List.mem_map.mpr ⟨_,on,vertexNames.apply_symm_apply _⟩
  have degreeExact (v : Fin (width*multiplier)) : (occurrences (fun i => (paths i).toFinset) v).card=degree := by
    have equal : occurrences (fun i => (paths i).toFinset) v=
        (occurrences (fun r => (support r).toFinset) (vertexNames.symm v)).map rowNames.toEmbedding := by
      ext i
      simp only [mem_occurrences,List.mem_toFinset,Finset.mem_map]
      constructor
      · intro on
        exact ⟨rowNames.symm i,(present i v).mp on,rowNames.apply_symm_apply _⟩
      · rintro ⟨r,on,rfl⟩
        apply (present _ _).mpr
        change vertexNames.symm v∈support (rowNames.symm (rowNames r))
        rwa [rowNames.symm_apply_apply]
    rw [equal,card_map]
    exact reducedWordBipartiteSupport_degree _
  exact ⟨multiplier,positive,paths,distinct,valid,free,length,degreeExact⟩

end OnlineReachabilityPreservers
