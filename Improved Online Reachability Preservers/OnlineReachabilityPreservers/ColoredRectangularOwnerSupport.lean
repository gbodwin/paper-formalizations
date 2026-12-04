import OnlineReachabilityPreservers.HighGirthRowSupportPacking
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth
import OnlineReachabilityPreservers.HalfSixShiftedSupportExact

/-! Chronological layers of high-girth rectangular owner supports. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

abbrev RectangularSupportGroup (w q radius : ℕ) := ReducedWordGroup (w*q) radius

/-- For every row color, an owner has one incident row. Each row contains
one owner from every owner color. -/
def rectangularOwnerSupport {w q radius : ℕ} (a : Fin w × RectangularSupportGroup w q radius) :
    List (Fin q × RectangularSupportGroup w q radius) :=
  List.ofFn fun c => (c, reducedWordPermutation (finProdFinEquiv (a.1,c)) * a.2)

theorem rectangularOwnerSupport_at_color {w q radius : ℕ}
    (a : Fin w × RectangularSupportGroup w q radius) (c : Fin q) (g : RectangularSupportGroup w q radius) :
    (c,g) ∈ rectangularOwnerSupport a ↔
      g = reducedWordPermutation (finProdFinEquiv (a.1,c))*a.2 := by
  simp only [rectangularOwnerSupport, List.mem_ofFn, Prod.mk.injEq]
  constructor
  · rintro ⟨c', rfl, equal⟩
    exact equal.symm
  · intro same
    exact ⟨c, rfl, same.symm⟩

theorem rectangularOwnerSupport_at_owner_color {w q radius : ℕ}
    (a : Fin w) (h : RectangularSupportGroup w q radius)
    (c : Fin q) (g : RectangularSupportGroup w q radius) :
    (c,g) ∈ rectangularOwnerSupport (a,h) ↔
      h = reducedWordPermutation (finProdFinEquiv (a,c))*g := by
  rw [rectangularOwnerSupport_at_color]
  have twice (x : RectangularSupportGroup w q radius) :
      reducedWordPermutation (finProdFinEquiv (a,c)) *
        (reducedWordPermutation (finProdFinEquiv (a,c))*x) = x := by
    rw [← mul_assoc, reducedWordPermutation_square, one_mul]
  constructor <;> intro eq
  · rw [eq, twice]
  · rw [eq, twice]

private theorem rectangularSupport_project {w q radius : ℕ}
    {a : Fin w × RectangularSupportGroup w q radius} {c : Fin q × RectangularSupportGroup w q radius}
    (on : c ∈ rectangularOwnerSupport a) : c.2 ∈ reducedWordSupport a.2 := by
  obtain ⟨c,g⟩ := c
  exact List.mem_ofFn.mpr ⟨finProdFinEquiv (a.1,c),
    ((rectangularOwnerSupport_at_color a c g).mp on).symm⟩

private def rectangularSupportHom (w q radius : ℕ) :
    pathIncidenceGraph (rectangularOwnerSupport (w := w) (q := q) (radius := radius)) →g
      pathIncidenceGraph (reducedWordSupport (size := w*q) (limit := radius)) :=
  pathIncidenceGraph_hom Prod.snd Prod.snd rectangularSupport_project

private theorem rectangularSupportHom_edge_injective {w q radius : ℕ} (positive : 0 < radius) :
    Set.InjOn (Sym2.map (rectangularSupportHom w q radius))
      (pathIncidenceGraph (rectangularOwnerSupport (w := w) (q := q) (radius := radius))).edgeSet := by
  apply pathIncidenceGraph_hom_edge_injective Prod.snd Prod.snd rectangularSupport_project
  rintro ⟨a,h⟩ ⟨b,h'⟩ ⟨c,g⟩ ⟨d,g'⟩ aOn bOn hEq gEq
  change h = h' at hEq
  change g = g' at gEq
  subst h'
  subst g'
  have aAt := (rectangularOwnerSupport_at_color (a,h) c g).mp aOn
  have bAt := (rectangularOwnerSupport_at_color (b,h) d g).mp bOn
  have edgeColor := reducedWordPermutation_injective positive (mul_right_cancel (aAt.symm.trans bAt))
  obtain ⟨ac, cd⟩ := Prod.mk.inj (finProdFinEquiv.injective edgeColor)
  exact ⟨Prod.ext ac rfl, Prod.ext cd rfl⟩

/-- The colored rectangular support can have girth as large as its
chosen reduced-word radius. -/
theorem rectangularOwnerSupport_egirth (w q radius : ℕ) (positive : 0 < radius) :
    (radius : ℕ∞) < (pathIncidenceGraph
      (rectangularOwnerSupport (w := w) (q := q) (radius := radius))).egirth :=
  high_girth_of_edge_injective_support_map (rectangularSupportHom w q radius)
    (rectangularSupportHom_edge_injective positive) (reducedWordSupport_egirth _ _)


open scoped Prod.Lex

section Layered

variable {w q radius : ℕ} {V : Type*}
local notation "Before" => SourceAudit.BeforeIn

abbrev LayeredOwner (w q radius : ℕ) := Fin w × RectangularSupportGroup w q radius
abbrev LayeredRow (w q radius : ℕ) := Fin q ×ₗ RectangularSupportGroup w q radius

def rectangularLayer {w q radius : ℕ} (a : LayeredOwner w q radius) (c : Fin q) :
    LayeredRow w q radius :=
  toLex (c, reducedWordPermutation (finProdFinEquiv (a.1,c)) * a.2)

def rectangularOwner {w q radius : ℕ} (i : LayeredRow w q radius) (a : Fin w) :
    LayeredOwner w q radius :=
  (a, reducedWordPermutation (finProdFinEquiv (a,(ofLex i).1)) * (ofLex i).2)

theorem rectangularLayer_owner {w q radius : ℕ} (i : LayeredRow w q radius) (a : Fin w) :
    rectangularLayer (rectangularOwner i a) (ofLex i).1 = i := by
  apply ofLex.injective
  refine Prod.ext rfl ?_
  change reducedWordPermutation (finProdFinEquiv (a,(ofLex i).1)) *
    (reducedWordPermutation (finProdFinEquiv (a,(ofLex i).1)) * (ofLex i).2) = (ofLex i).2
  rw [← mul_assoc, reducedWordPermutation_square, one_mul]

theorem rectangularOwner_layer {w q radius : ℕ} (owner : LayeredOwner w q radius) (c : Fin q) :
    rectangularOwner (rectangularLayer owner c) owner.1 = owner := by
  refine Prod.ext rfl ?_
  change reducedWordPermutation (finProdFinEquiv (owner.1,c)) *
    (reducedWordPermutation (finProdFinEquiv (owner.1,c)) * owner.2) = owner.2
  rw [← mul_assoc, reducedWordPermutation_square, one_mul]

def rectangularLayeredRows (tile : Fin q → List V) (i : LayeredRow w q radius) :
    List (LayeredOwner w q radius × V) :=
  (List.finRange w).flatMap fun a => (tile (ofLex i).1).map (fun v => (rectangularOwner i a, v))

private theorem layerRows_segment_sublist (tile : Fin q → List V)
    (i : LayeredRow w q radius) (a : Fin w) :
    ((tile (ofLex i).1).map (fun v => (rectangularOwner i a,v))).Sublist
      (rectangularLayeredRows tile i) := by
  apply List.sublist_flatten_of_mem
  exact List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩

theorem rectangularLayeredRows_mem {tile : Fin q → List V}
    {i : LayeredRow w q radius} {owner : LayeredOwner w q radius} {v : V} :
    (owner,v) ∈ rectangularLayeredRows tile i ↔
      v ∈ tile (ofLex i).1 ∧ rectangularLayer owner (ofLex i).1 = i := by
  constructor
  · intro on
    obtain ⟨a,_,atA⟩ := List.mem_flatMap.mp on
    obtain ⟨point,present,equal⟩ := List.mem_map.mp atA
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal.symm
    exact ⟨present,rectangularLayer_owner i a⟩
  · rintro ⟨present,eq⟩
    have fromOwner : rectangularOwner i owner.1 = owner := eq ▸ rectangularOwner_layer owner (ofLex i).1
    exact (layerRows_segment_sublist tile i owner.1).subset
      (List.mem_map.mpr ⟨v,present,congrArg (fun a => (a,v)) fromOwner⟩)

theorem rectangularLayeredRows_simple {tile : Fin q → List V}
    (simple : ∀ c, (tile c).Nodup) (i : LayeredRow w q radius) :
    (rectangularLayeredRows tile i).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => (simple _).map (fun _ _ same => congrArg Prod.snd same), ?_⟩
  apply (List.nodup_finRange w).imp
  intro a b apart
  apply List.disjoint_left.mpr
  intro label onA onB
  obtain ⟨x,_,first⟩ := List.mem_map.mp onA
  obtain ⟨y,_,second⟩ := List.mem_map.mp onB
  exact apart (congrArg (fun z => z.1.1) (first.trans second.symm))

theorem rectangularLayeredRows_length (tile : Fin q → List V) (i : LayeredRow w q radius) :
    (rectangularLayeredRows tile i).length = w*(tile (ofLex i).1).length := by
  simp [rectangularLayeredRows,List.length_flatMap,List.map_const']

variable [DecidableEq V] [DecidableEq (RectangularSupportGroup w q radius)]

theorem rectangularLayeredRows_step {tile : Fin q → List V} (simple : ∀ c, (tile c).Nodup)
    (owner : LayeredOwner w q radius) {i : LayeredRow w q radius} {u v : V}
    (row : rectangularLayer owner (ofLex i).1 = i)
    (h : Before tile (ofLex i).1 u v) :
    Before (rectangularLayeredRows tile) i (owner,u) (owner,v) := by
  have fromOwner : rectangularOwner i owner.1 = owner := row ▸ rectangularOwner_layer owner (ofLex i).1
  let mapVertex (x : V) : LayeredOwner w q radius × V := (rectangularOwner i owner.1,x)
  have mapSimple : ((tile (ofLex i).1).map mapVertex).Nodup :=
    (simple _).map (fun _ _ eq => congrArg Prod.snd eq)
  have onSegment := listBefore_map mapVertex mapSimple h
  have onRow : Before (rectangularLayeredRows tile) i (mapVertex u) (mapVertex v) :=
    listBefore_of_sublist (rectangularLayeredRows_simple simple i) (layerRows_segment_sublist tile i owner.1)
      (show Before (fun j => (tile (ofLex j).1).map fun x => (rectangularOwner j owner.1,x))
        i (mapVertex u) (mapVertex v) from onSegment)
  simpa only [mapVertex,fromOwner] using onRow

theorem rectangularLayeredRows_step_of_same_owner {tile : Fin q → List V}
    (simple : ∀ c, (tile c).Nodup) {owner : LayeredOwner w q radius}
    {i : LayeredRow w q radius} {u v : V}
    (h : Before (rectangularLayeredRows tile) i (owner,u) (owner,v)) :
    Before tile (ofLex i).1 u v := by
  have hu := rectangularLayeredRows_mem.mp h.1
  have hv := rectangularLayeredRows_mem.mp h.2.1
  have apart : u ≠ v := fun eq => listBefore_ne h (congrArg (fun x => (owner,x)) eq)
  rcases listBefore_total hu.1 hv.1 apart with forward | backward
  · exact forward
  · exact (lt_asymm h.2.2 (rectangularLayeredRows_step simple owner hu.2 backward).2.2).elim


/-- Owner supports in the lexicographic arrival order used by the rows. -/
def rectangularLayeredOwnerSupport (owner : LayeredOwner w q radius) :
    List (LayeredRow w q radius) :=
  (rectangularOwnerSupport owner).map toLex

omit [DecidableEq (RectangularSupportGroup w q radius)] in
theorem rectangularLayeredOwnerSupport_mem {owner : LayeredOwner w q radius} {i : LayeredRow w q radius} :
    i ∈ rectangularLayeredOwnerSupport owner ↔ rectangularLayer owner (ofLex i).1 = i := by
  simp only [rectangularLayeredOwnerSupport, List.mem_map]
  constructor
  · rintro ⟨r, on, rfl⟩
    have eq := (rectangularOwnerSupport_at_color owner r.1 r.2).mp on
    exact congrArg toLex (Prod.ext rfl eq.symm)
  · intro eq
    refine ⟨ofLex i, ?_, toLex_ofLex i⟩
    exact (rectangularOwnerSupport_at_color owner (ofLex i).1 (ofLex i).2).mpr
      (congrArg (fun j : LayeredRow w q radius => (ofLex j).2) eq).symm

omit [DecidableEq (RectangularSupportGroup w q radius)] in
theorem rectangularLayeredOwnerSupport_egirth (positive : 0 < radius) :
    (radius : ℕ∞) < (pathIncidenceGraph
      (rectangularLayeredOwnerSupport (w := w) (q := q) (radius := radius))).egirth := by
  refine (rectangularOwnerSupport_egirth w q radius positive).trans_le
    (pathIncidenceGraph_egirth_le_of_embedding id ofLex Function.injective_id ofLex.injective ?_)
  intro owner i on
  obtain ⟨r,rOn,rfl⟩ := List.mem_map.mp on
  exact rOn

omit [DecidableEq V] in
/-- Nonempty tile rows give distinct glued rows as soon as the owner
support excludes four-cycles and each row meets at least two owners. -/
theorem rectangularLayeredRows_distinct {tile : Fin q → List V} (nonempty : ∀ c, tile c ≠ [])
    (wide : 2 ≤ w) (longRadius : 4 ≤ radius) :
    Function.Injective (rectangularLayeredRows (w := w) (radius := radius) tile) := by
  intro i j equal
  by_contra apart
  let a : Fin w := ⟨0, by omega⟩
  let b : Fin w := ⟨1, by omega⟩
  obtain ⟨v,on⟩ := List.exists_mem_of_ne_nil _ (nonempty (ofLex i).1)
  have first (c : Fin w) : (rectangularOwner i c,v) ∈ rectangularLayeredRows tile i :=
    rectangularLayeredRows_mem.mpr ⟨on,rectangularLayer_owner i c⟩
  have support (c : Fin w) : i ∈ rectangularLayeredOwnerSupport (rectangularOwner i c) ∧
      j ∈ rectangularLayeredOwnerSupport (rectangularOwner i c) :=
    ⟨rectangularLayeredOwnerSupport_mem.mpr (rectangularLayer_owner i c),
      rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp (equal ▸ first c)).2⟩
  have different : rectangularOwner i a ≠ rectangularOwner i b := by
    intro same
    have e := congrArg (fun z : LayeredOwner w q radius => z.1.val) same
    simp [rectangularOwner,a,b] at e
  have girth : (4 : ℕ∞) < (pathIncidenceGraph
      (rectangularLayeredOwnerSupport (w := w) (q := q) (radius := radius))).egirth :=
    (show (4 : ℕ∞) ≤ (radius : ℕ∞) by exact_mod_cast longRadius).trans_lt
      (rectangularLayeredOwnerSupport_egirth (by omega : 0 < radius))
  exact apart (pathIncidenceGraph_unique_intersections_of_egirth girth different
    (support a).1 (support b).1 (support a).2 (support b).2)

end Layered

section Order

variable {w q radius : ℕ} {V : Type*} [DecidableEq V] [LinearOrder (RectangularSupportGroup w q radius)]
local notation "Before" => SourceAudit.BeforeIn

theorem rectangularLayer_lt_iff (owner : LayeredOwner w q radius) (c d : Fin q) :
    rectangularLayer owner c < rectangularLayer owner d ↔ c < d := by
  constructor
  · intro lt
    have le : c ≤ d := Prod.Lex.monotone_fst_ofLex lt.le
    exact le.lt_of_ne fun eq => lt.ne (congrArg (rectangularLayer owner) eq)
  · intro lt
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt)

/-- Lexicographic layers preserve the arrival order of each tile. High
girth forces any short bridge to project into one such tile. -/
theorem rectangularLayeredRows_halfFree {tile : Fin q → List V}
    (simple : ∀ c, (tile c).Nodup) {k : ℕ} (free : HalfBridgeFree (Before tile) k)
    (girth : 2*k ≤ radius) (positive : 0 < radius) :
    HalfBridgeFree (Before (rectangularLayeredRows (w := w) (radius := radius) tile)) k := by
  intro d fit b early
  let owner := (b.vertex 0).1
  have member {i : LayeredRow w q radius} {v : LayeredOwner w q radius × V}
      (on : v ∈ rectangularLayeredRows tile i) : i ∈ rectangularLayeredOwnerSupport v.1 :=
    rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp on).2
  have hi : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph
      (rectangularLayeredOwnerSupport (w := w) (q := q) (radius := radius))).egirth :=
    (show ((2*k : ℕ) : ℕ∞) ≤ (radius : ℕ∞) by exact_mod_cast girth).trans_lt
      (rectangularLayeredOwnerSupport_egirth positive)
  have same (i : Fin (d+2)) : (b.vertex i).1 = owner :=
    b.same_groups_of_high_girth_row_support Prod.fst rectangularLayeredOwnerSupport
      (fun {_ _} => member) fit hi i
  let parent (i : LayeredRow w q radius) := (ofLex i).1
  have row {i : LayeredRow w q radius} {j : Fin (d+2)}
      (on : b.vertex j ∈ rectangularLayeredRows tile i) : rectangularLayer owner (parent i) = i := by
    rw [← same j]
    exact (rectangularLayeredRows_mem.mp on).2
  have bridgeArc (i : Fin (d+1)) := row (b.arcStep i).1
  have bridgeRiver := row b.riverStep.1
  have lift {i : LayeredRow w q radius} {a z : Fin (d+2)}
      (step : Before (rectangularLayeredRows tile) i (b.vertex a) (b.vertex z)) :
      Before tile (parent i) (b.vertex a).2 (b.vertex z).2 := by
    have pair (j : Fin (d+2)) : b.vertex j = (owner,(b.vertex j).2) := Prod.ext (same j) rfl
    have sameOwner : Before (rectangularLayeredRows tile) i (owner,(b.vertex a).2)
        (owner,(b.vertex z).2) := by
      rw [← pair a, ← pair z]
      exact step
    exact rectangularLayeredRows_step_of_same_owner simple sameOwner
  let original : Bridge (Before tile) d :=
    ⟨(fun i => (b.vertex i).2), parent ∘ b.arc, parent b.river,
      (fun {i j} eq => b.distinctVertices (Prod.ext ((same i).trans (same j).symm) eq)),
      (fun {i j} eq => b.distinctArcs ((bridgeArc i).symm.trans
        ((congrArg (rectangularLayer owner) eq).trans (bridgeArc j)))),
      (fun i eq => b.river_ne_arc i (bridgeRiver.symm.trans
        ((congrArg (rectangularLayer owner) eq).trans (bridgeArc i)))),
      lift b.riverStep, fun i => lift (b.arcStep i)⟩
  have arrives : parent (b.arc (Fin.last d)) < parent b.river := by
    apply (rectangularLayer_lt_iff owner _ _).mp
    rw [bridgeArc,bridgeRiver]
    exact early
  exact free fit original arrives


section Shifted

variable [Fintype (RectangularSupportGroup w q radius)]

def rectangularLayerEmbedding (owner : LayeredOwner w q radius) :
    Fin q ↪ LayeredRow w q radius :=
  ⟨rectangularLayer owner, fun _ _ same => congrArg (fun i : LayeredRow w q radius => (ofLex i).1) same⟩

/-- The rows at an occupied label are exactly the owner's local rows,
embedded in their original arrival order. -/
theorem rectangularLayeredRows_occurrences (tile : Fin q → List V)
    (owner : LayeredOwner w q radius) (v : V) :
    occurrences (fun i => (rectangularLayeredRows tile i).toFinset) (owner,v) =
      (occurrences (fun c => (tile c).toFinset) v).map (rectangularLayerEmbedding owner) := by
  ext i
  simp only [mem_occurrences, List.mem_toFinset, rectangularLayeredRows_mem,
    mem_map, rectangularLayerEmbedding]
  constructor
  · exact fun ⟨present,eq⟩ => ⟨(ofLex i).1,present,eq⟩
  · rintro ⟨c,present,rfl⟩
    exact ⟨present,rfl⟩

theorem rectangularLayeredRows_arrival_rank (tile : Fin q → List V)
    (owner : LayeredOwner w q radius) (v : V) (c : Fin q) :
    listVertexArrivalRank (rectangularLayeredRows tile) (rectangularLayer owner c) (owner,v) =
      listVertexArrivalRank tile c v := by
  unfold listVertexArrivalRank
  rw [rectangularLayeredRows_occurrences]
  have precedes : predecessors
      ((occurrences (fun c => (tile c).toFinset) v).map (rectangularLayerEmbedding owner))
        (rectangularLayer owner c) =
      (predecessors (occurrences (fun c => (tile c).toFinset) v) c).map (rectangularLayerEmbedding owner) := by
    ext i
    simp only [predecessors, mem_filter, mem_map, rectangularLayerEmbedding]
    constructor
    · rintro ⟨⟨d,on,rfl⟩,before⟩
      exact ⟨d,⟨on,(rectangularLayer_lt_iff owner d c).mp before⟩,rfl⟩
    · rintro ⟨d,⟨on,before⟩,rfl⟩
      exact ⟨⟨d,on,rfl⟩,(rectangularLayer_lt_iff owner d c).mpr before⟩
  rw [precedes, card_map]

def layeredCopy (owner : LayeredOwner w q radius) (x : V × ℕ) :
    (LayeredOwner w q radius × V) × ℕ :=
  ((owner,x.1),x.2)

omit [DecidableEq V] [LinearOrder (RectangularSupportGroup w q radius)]
  [Fintype (RectangularSupportGroup w q radius)] in
theorem layeredCopy_injective (owner : LayeredOwner w q radius) :
    Function.Injective (layeredCopy (V := V) owner) :=
  fun _ _ eq => Prod.ext (congrArg (fun z => z.1.2) eq) (congrArg (fun z : (LayeredOwner w q radius × V) × ℕ => z.2) eq)

private theorem shiftedRectangular_sublist (tile : Fin q → List V) (owner : LayeredOwner w q radius)
    (D : ℕ) (shift : LayeredOwner w q radius × V → ℕ) (c : Fin q) :
    ((shiftedListVertexPaths tile D (fun v => shift (owner,v)) c).map (layeredCopy owner)).Sublist
      (shiftedListVertexPaths (rectangularLayeredRows tile) D shift (rectangularLayer owner c)) := by
  have sub : ((tile c).map (fun v => (owner,v))).Sublist
      (rectangularLayeredRows tile (rectangularLayer owner c)) := by
    simpa only [rectangularOwner_layer, show (ofLex (rectangularLayer owner c)).1 = c from rfl] using
      layerRows_segment_sublist tile (rectangularLayer owner c) owner.1
  have mapped := sub.map (fun x => (x,
    (listVertexArrivalRank (rectangularLayeredRows tile) (rectangularLayer owner c) x+shift x)/D))
  simpa only [shiftedListVertexPaths, List.map_map, Function.comp_def, layeredCopy,
    rectangularLayeredRows_arrival_rank] using mapped

/-- If the global degree copies preserve the selected half-bridge cutoff,
each owner's local degree copies with the induced shifts do too. -/
theorem rectangularLayeredRows_shifted_halfFree_local {tile : Fin q → List V} {k : ℕ}
    (simple : ∀ c, (tile c).Nodup) (D : ℕ) (shift : LayeredOwner w q radius × V → ℕ)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths (rectangularLayeredRows tile) D shift)) k)
    (owner : LayeredOwner w q radius) :
    HalfBridgeFree (Before (shiftedListVertexPaths tile D (fun v => shift (owner,v)))) k := by
  intro d fit b early
  let localSteps := shiftedListVertexPaths tile D (fun v => shift (owner,v))
  let globalSteps := shiftedListVertexPaths (rectangularLayeredRows tile) D shift
  have step {i x y} (h : Before localSteps i x y) :
      Before (fun j => globalSteps (rectangularLayer owner j)) i (layeredCopy owner x) (layeredCopy owner y) := by
    have mapSimple : ((localSteps i).map (layeredCopy owner)).Nodup :=
      ((simple i).map (fun _ _ eq => congrArg Prod.fst eq)).map (layeredCopy_injective owner)
    have globalSimple : (globalSteps (rectangularLayer owner i)).Nodup :=
      (rectangularLayeredRows_simple simple _).map (fun _ _ eq => congrArg Prod.fst eq)
    exact listBefore_of_sublist globalSimple (shiftedRectangular_sublist tile owner D shift i)
      (listBefore_map (layeredCopy owner) mapSimple h)
  let lifted := (b.mapVertices (layeredCopy owner) (layeredCopy_injective owner)
    (fun _ _ _ h => step h)).mapPaths (rectangularLayer owner)
      (after := Before globalSteps) (rectangularLayerEmbedding owner).injective (fun _ _ _ h => h)
  exact safe fit lifted ((rectangularLayer_lt_iff owner _ _).mpr early)


/-- The global occupied copies are partitioned by owner. Their local
sizes add without padding or any charge for empty block positions. -/
theorem rectangularLayeredRows_shifted_support_card (tile : Fin q → List V)
    (D : ℕ) (shift : LayeredOwner w q radius × V → ℕ) :
    (univ.biUnion (fun i => (shiftedListVertexPaths (rectangularLayeredRows tile) D shift i).toFinset)).card =
      ∑ owner : LayeredOwner w q radius,
        (univ.biUnion (fun c =>
          (shiftedListVertexPaths tile D (fun v => shift (owner,v)) c).toFinset)).card := by
  classical
  let support (owner : LayeredOwner w q radius) : Finset (V × ℕ) :=
    univ.biUnion (fun c => (shiftedListVertexPaths tile D (fun v => shift (owner,v)) c).toFinset)
  let part (owner : LayeredOwner w q radius) := (support owner).image (layeredCopy owner)
  have exactSupport :
      (univ.biUnion (fun i => (shiftedListVertexPaths (rectangularLayeredRows tile) D shift i).toFinset)) =
        univ.biUnion part := by
    ext cell
    constructor
    · intro present
      obtain ⟨i,_,member⟩ := mem_biUnion.mp present
      obtain ⟨⟨owner,v⟩,k⟩ := cell
      obtain ⟨inRow,rank⟩ := mem_shiftedListVertexPaths.mp (List.mem_toFinset.mp member)
      obtain ⟨inTile,ownRow⟩ := rectangularLayeredRows_mem.mp inRow
      let c := (ofLex i).1
      have localRank : (listVertexArrivalRank tile c v + shift (owner,v))/D = k := by
        have liftedRank := rectangularLayeredRows_arrival_rank tile owner v c
        rw [show rectangularLayer owner c = i from ownRow] at liftedRank
        rwa [← liftedRank]
      exact mem_biUnion.mpr ⟨owner,mem_univ _,mem_image.mpr ⟨(v,k),
        mem_biUnion.mpr ⟨c,mem_univ _,List.mem_toFinset.mpr
          (mem_shiftedListVertexPaths.mpr ⟨inTile,localRank⟩)⟩,rfl⟩⟩
    · intro present
      obtain ⟨owner,_,ownerOn⟩ := mem_biUnion.mp present
      obtain ⟨v,on,rfl⟩ := mem_image.mp ownerOn
      obtain ⟨c,_,localOn⟩ := mem_biUnion.mp on
      exact mem_biUnion.mpr ⟨rectangularLayer owner c, mem_univ _, List.mem_toFinset.mpr
        ((shiftedRectangular_sublist tile owner D shift c).subset
          (List.mem_map_of_mem (List.mem_toFinset.mp localOn)))⟩
  have disjoint : ((univ : Finset (LayeredOwner w q radius)) : Set (LayeredOwner w q radius)).PairwiseDisjoint part := by
    intro a _ b _ apart
    apply Finset.disjoint_left.mpr
    intro cell onA onB
    obtain ⟨v,_,rfl⟩ := mem_image.mp onA
    obtain ⟨z,_,same⟩ := mem_image.mp onB
    exact apart (congrArg (fun x : (LayeredOwner w q radius × V) × ℕ => x.1.1) same).symm
  rw [exactSupport,card_biUnion disjoint]
  exact sum_congr rfl (fun owner _ => card_image_of_injective _ (layeredCopy_injective owner))


omit [DecidableEq V] [LinearOrder (RectangularSupportGroup w q radius)] in
/-- Every local incidence is used once for each owner. -/
theorem rectangularLayeredRows_mass (tile : Fin q → List V) :
    (∑ i : LayeredRow w q radius, (rectangularLayeredRows tile i).length) =
      (w*Fintype.card (RectangularSupportGroup w q radius)) * (∑ c, (tile c).length) := by
  rw [Fintype.sum_equiv ofLex _ (fun i => w*(tile i.1).length)
    (fun i => rectangularLayeredRows_length tile i), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul]
  have factor : (∑ c : Fin q, w*(tile c).length) = w*(∑ c : Fin q, (tile c).length) :=
    (Finset.mul_sum ..).symm
  calc
    _ = Fintype.card (RectangularSupportGroup w q radius) * (∑ c : Fin q, w*(tile c).length) :=
      (Finset.mul_sum ..).symm
    _ = _ := by rw [factor]; ring

/-- A lower bound for the copy budget of safe local shifts also holds
for each owner in the layered family. -/
theorem rectangularLayeredRows_shifted_support_lower {tile : Fin q → List V} {k D count : ℕ}
    (simple : ∀ c, (tile c).Nodup)
    (lower : ∀ shift : V → ℕ, (∀ v, shift v < D) →
      HalfBridgeFree (Before (shiftedListVertexPaths tile D shift)) k →
      count ≤ (univ.biUnion fun i => (shiftedListVertexPaths tile D shift i).toFinset).card)
    (shift : LayeredOwner w q radius × V → ℕ) (fit : ∀ v, shift v < D)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths (rectangularLayeredRows tile) D shift)) k) :
    (w*Fintype.card (RectangularSupportGroup w q radius))*count ≤
      (univ.biUnion fun i => (shiftedListVertexPaths (rectangularLayeredRows tile) D shift i).toFinset).card := by
  rw [rectangularLayeredRows_shifted_support_card]
  have perOwner (owner : LayeredOwner w q radius) : count ≤
      (univ.biUnion fun i => (shiftedListVertexPaths tile D (fun v => shift (owner,v)) i).toFinset).card :=
    lower _ (fun v => fit (owner,v)) (rectangularLayeredRows_shifted_halfFree_local simple D shift safe owner)
  simpa only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := univ) (fun owner (_ : owner ∈ univ) => perOwner owner)

omit [LinearOrder (RectangularSupportGroup w q radius)] in
/-- The original degree width is invariant, and the path-width
numerator gains the number of owners in each global row. -/
theorem rectangularLayeredRows_original_widths {n : ℕ} (tile : Fin q → List (Fin n))
    (positive : 0 < w) :
    let M := ∑ c, (tile c).length
    let mass := ∑ i : LayeredRow w q radius, (rectangularLayeredRows tile i).length
    4*mass/Fintype.card (LayeredOwner w q radius × Fin n) = 4*M/n ∧
    4*mass/Fintype.card (LayeredRow w q radius) = 4*w*M/q := by
  let H := Fintype.card (RectangularSupportGroup w q radius)
  let M := ∑ c, (tile c).length
  have hPos : 0 < H := Fintype.card_pos_iff.mpr ⟨1⟩
  have cards : Fintype.card (LayeredRow w q radius) = q*H := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr
      (ofLex : LayeredRow w q radius ≃ Fin q × RectangularSupportGroup w q radius)
  dsimp only
  rw [rectangularLayeredRows_mass, cards]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change 4*((w*H)*M)/((w*H)*n) = 4*M/n ∧ 4*((w*H)*M)/(q*H) = 4*w*M/q
  constructor
  · rw [show 4*((w*H)*M) = (w*H)*(4*M) by ring, Nat.mul_div_mul_left _ _ (Nat.mul_pos positive hPos)]
  · rw [show 4*((w*H)*M) = (4*w*M)*H by ring, Nat.mul_div_mul_right _ _ hPos]

end Shifted
end Order
end OnlineReachabilityPreservers
