import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-! Place an ordered template in each high-girth incidence support. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private abbrev templateRowIndex (n t : ℕ) : Fin n × Fin t ≃ Fin (n*t) := finProdFinEquiv

/-- Keep the template's order within each support and number its rows
consecutively before moving to the next support. -/
def supportTemplateRows {n t : ℕ} {U V : Type*} (template : Fin t → List U)
    (embed : Fin n → U ↪ V) (i : Fin (n*t)) : List V :=
  let label := (templateRowIndex n t).symm i
  (template label.2).map (embed label.1)

private theorem mappedTemplate_before_iff {t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
    {template : Fin t → List U} (f : U ↪ V) {i : Fin t} {x y : U} (simple : (template i).Nodup) :
    Before (fun j => (template j).map f) i (f x) (f y) ↔ Before template i x y := by
  let project := Function.invFun f
  have inverse (a : U) : project (f a)=a := Function.leftInverse_invFun f.injective a
  have composition : project ∘ f=id := funext inverse
  have lists (j : Fin t) : ((template j).map f).map project=template j := by
    rw [List.map_map,composition,List.map_id_fun]
    rfl
  constructor
  · intro mapped
    have ordered := listBefore_map project ((lists i).symm ▸ simple) mapped
    change project (f x)∈((template i).map f).map project ∧
      project (f y)∈((template i).map f).map project ∧
      (((template i).map f).map project).idxOf (project (f x))<
        (((template i).map f).map project).idxOf (project (f y)) at ordered
    simpa only [SourceAudit.BeforeIn,lists,inverse] using ordered
  · exact listBefore_map f (simple.map f.injective)

/-- Girth confines a short bridge to a single support, where the
original template's full bridge exclusion applies. -/
theorem supportTemplateRows_fullFree {n t cutoff : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] [Nonempty U]
    (template : Fin t → List U) (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (free : BridgeFree (Before template) cutoff)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph supports).egirth) :
    BridgeFree (Before (supportTemplateRows template embed)) cutoff := by
  classical
  intro d short
  refine ⟨fun bridge => ?_⟩
  let label := (templateRowIndex n t).symm
  let owner (i : Fin (n*t)) := (label i).1
  let slot (i : Fin (n*t)) := (label i).2
  let g := owner bridge.river
  have on {i x} (present : x∈supportTemplateRows template embed i) : x∈supports (owner i) := by
    obtain ⟨v,_,equal⟩ := List.mem_map.mp present
    exact equal ▸ covered (owner i) v
  have fixed := bridge.owners_eq_river_of_egirth owner (fun {_ _} => on) short girth
  let project := Function.invFun (embed g)
  have left (v : U) : project (embed g v)=v := Function.leftInverse_invFun (embed g).injective v
  have right {i v} (owned : owner i=g) (present : v∈supportTemplateRows template embed i) : embed g (project v)=v := by
    obtain ⟨x,_,equal⟩ := List.mem_map.mp present
    change embed (owner i) x=v at equal
    rw [owned] at equal
    rw [← equal,left]
  let vertex := project ∘ bridge.vertex
  have recover (i : Fin (d+2)) : embed g (vertex i)=bridge.vertex i := by
    cases i using Fin.lastCases with
    | last => exact right rfl bridge.riverStep.2.1
    | cast j => exact right (fixed j) (bridge.arcStep j).1
  have step {i : Fin (n*t)} (owned : owner i=g) {a b : Fin (d+2)}
      (ordered : Before (supportTemplateRows template embed) i (bridge.vertex a) (bridge.vertex b)) :
      Before template (slot i) (vertex a) (vertex b) := by
    rw [← recover a,← recover b] at ordered
    apply (mappedTemplate_before_iff (embed g) (simple (slot i))).mp
    change (embed g (vertex a))∈(template (slot i)).map (embed (owner i)) ∧
      (embed g (vertex b))∈(template (slot i)).map (embed (owner i)) ∧
      ((template (slot i)).map (embed (owner i))).idxOf (embed g (vertex a)) <
        ((template (slot i)).map (embed (owner i))).idxOf (embed g (vertex b)) at ordered
    simpa only [SourceAudit.BeforeIn,owned] using ordered
  have sameRow {i j : Fin (n*t)} (one : owner i=g) (two : owner j=g) (same : slot i=slot j) : i=j :=
    label.injective (Prod.ext (one.trans two.symm) same)
  let reduced : Bridge (Before template) d :=
    { vertex
      arc := slot ∘ bridge.arc
      river := slot bridge.river
      distinctVertices := fun i j equal => bridge.distinctVertices
        ((recover i).symm.trans ((congrArg (embed g) equal).trans (recover j)))
      distinctArcs := fun i j equal => bridge.distinctArcs (sameRow (fixed i) (fixed j) equal)
      river_ne_arc := fun i equal => bridge.river_ne_arc i (sameRow rfl (fixed i) equal)
      riverStep := step rfl bridge.riverStep
      arcStep := fun i => step (fixed i) (bridge.arcStep i) }
  exact (free short).false reduced

private theorem templateRowIndex_lt_iff {n t : ℕ} (g : Fin n) (a b : Fin t) :
    templateRowIndex n t (g,a) < templateRowIndex n t (g,b) ↔ a < b := by
  change a.val+t*g.val < b.val+t*g.val ↔ a.val < b.val
  omega

/-- Across distinct supports at most one vertex is shared. Opposite
pruning therefore agrees with the local pruning on each template,
with the arrival order inside each support unchanged. -/
theorem removeOppositeIntersections_supportTemplateRows {n t : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] [Nonempty U]
    (template : Fin t → List U) (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x∈supports g)
    (girth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    removeOppositeIntersections (supportTemplateRows template embed)=
      supportTemplateRows (removeOppositeIntersections template) embed := by
  classical
  let index := templateRowIndex n t
  let raw := supportTemplateRows template embed
  let localKept := removeOppositeIntersections template
  let localSimple (i : Fin t) : (localKept i).Nodup :=
    (removeOppositeIntersections_sublist template i).nodup (simple i)
  let expected := supportTemplateRows localKept embed
  have coveredRaw {i x} (present : x∈raw i) : x∈supports (index.symm i).1 := by
    obtain ⟨v,_,image⟩ := List.mem_map.mp present
    exact image ▸ covered _ v
  have equality (rank : ℕ) (i : Fin (n*t)) (atRank : i.val=rank) :
      removeOppositeIntersections raw i=expected i := by
    induction rank using Nat.strong_induction_on generalizing i with
    | h rank ih =>
      let g := (index.symm i).1
      let r := (index.symm i).2
      have code : index (g,r)=i := index.apply_symm_apply i
      have earlierKept (j : Fin (n*t)) (earlier : j < i) :
          removeOppositeIntersections raw j=(localKept (index.symm j).2).map (embed (index.symm j).1) :=
        ih j.val (atRank ▸ (show j.val < i.val from earlier)) j rfl
      change removeOppositeIntersections raw i=(removeOppositeIntersections template r).map (embed g)
      conv_lhs => rw [removeOppositeIntersections]
      rw [show raw i=(template r).map (embed g) from rfl,List.filter_map]
      conv_rhs => rw [removeOppositeIntersections]
      congr 1
      apply List.filter_congr
      intro v _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,decide_eq_true_eq]
      apply not_congr
      constructor
      · rintro ⟨⟨j,earlier⟩,w,forward,backward⟩
        have forwardStep : Before raw i (embed g v) w := forward
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp forwardStep.2.1
        have reverseStep : Before (removeOppositeIntersections raw) j (embed g u) (embed g v) := backward
        have sub := removeOppositeIntersections_sublist raw j
        have sameOwner : (index.symm j).1=g := by
          by_contra different
          apply listBefore_ne forwardStep
          exact pathIncidenceGraph_unique_intersections_of_egirth girth (fun same => different same.symm)
            (covered g v) (coveredRaw (sub.subset reverseStep.2.1))
            (covered g u) (coveredRaw (sub.subset reverseStep.1))
        let q := (index.symm j).2
        have earlierCode : index (g,q)=j := by
          apply index.symm.injective
          rw [index.symm_apply_apply]
          exact Prod.ext sameOwner.symm rfl
        have localEarlier : q < r := (templateRowIndex_lt_iff g q r).mp (earlierCode.symm ▸ code.symm ▸ earlier)
        have reversed : Before (fun j => (localKept j).map (embed g)) q (embed g u) (embed g v) := by
          change (embed g u)∈removeOppositeIntersections raw j ∧ (embed g v)∈removeOppositeIntersections raw j ∧
            (removeOppositeIntersections raw j).idxOf (embed g u)<
              (removeOppositeIntersections raw j).idxOf (embed g v) at reverseStep
          simpa only [SourceAudit.BeforeIn,earlierKept j earlier,sameOwner,q] using reverseStep
        exact ⟨⟨q,localEarlier⟩,u,(mappedTemplate_before_iff (embed g) (simple r)).mp forward,
          (mappedTemplate_before_iff (embed g) (localSimple q)).mp reversed⟩
      · rintro ⟨⟨q,earlier⟩,u,forward,backward⟩
        let j := index (g,q)
        have earlierGlobal : j < i := code ▸ (templateRowIndex_lt_iff g q r).mpr earlier
        have cleaned : removeOppositeIntersections raw j=(localKept q).map (embed g) := by
          rw [earlierKept j earlierGlobal]
          simp only [j,index.symm_apply_apply]
        have forwardGlobal := (mappedTemplate_before_iff (embed g) (simple r)).mpr forward
        have backwardGlobal := (mappedTemplate_before_iff (embed g) (localSimple q)).mpr backward
        refine ⟨⟨j,earlierGlobal⟩,embed g u,forwardGlobal,?_⟩
        change (embed g u)∈removeOppositeIntersections raw j ∧ (embed g v)∈removeOppositeIntersections raw j ∧
          (removeOppositeIntersections raw j).idxOf (embed g u)<
            (removeOppositeIntersections raw j).idxOf (embed g v)
        rw [cleaned]
        exact backwardGlobal
  funext i
  exact equality i.val i rfl

end OnlineReachabilityPreservers
