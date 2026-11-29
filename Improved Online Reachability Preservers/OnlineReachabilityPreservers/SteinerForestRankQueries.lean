import OnlineReachabilityPreservers.SteinerForestMetricQueries
import OnlineReachabilityPreservers.SteinerForestRankFields
import OnlineReachabilityPreservers.SteinerUnaryForestArcShapeMachine

/-! Read a forest candidate's directed graph queries from two decoded vertex records. -/
namespace OnlineReachabilityPreservers

private def forestNumericLinkQueries (u v : ℕ) (leftSide rightSide : Bool) (left right : List ℕ) :
    Option (List (ℕ × ℕ)) :=
  if u = v then
    if leftSide = false ∧ rightSide = false ∧ left ≠ [] ∧ right = left.dropLast then
      some (forestHistoryLinkQueries false u left)
    else if leftSide = true ∧ rightSide = true ∧ right ≠ [] ∧ left = right.dropLast then
      some (forestHistoryLinkQueries true u right)
    else if leftSide = false ∧ rightSide = true ∧ left = [] ∧ right = [] then
      some []
    else none
  else none

/-- Check the copied layers and local history shape using the decoded vertex fields. -/
def steinerForestFieldsArcQueries (left right : SteinerForestRankFields) : Option (List (ℕ × ℕ)) :=
  if left.layer = 0 ∧ right.layer = 0 then
    forestNumericLinkQueries left.root right.root left.outward right.outward left.history right.history
  else none

/-- The final directed price query uses the two labels at the ends of the candidate. -/
def steinerForestFieldsArcEndpoints (left right : SteinerForestRankFields) : ℕ × ℕ :=
  (left.originalLabel,right.originalLabel)

private def forestPairValues {n : ℕ} (edge : Fin n × Fin n) : ℕ × ℕ :=
  (edge.1.val,edge.2.val)

private theorem forestHistoryLinkQueries_values {n : ℕ} (outward : Bool) (root : Fin n) (history : List (Fin n)) :
    (forestHistoryLinkQueries outward root history).map forestPairValues =
      forestHistoryLinkQueries outward root.val (history.map Fin.val) := by
  induction history generalizing root with
  | nil => rfl
  | cons label rest ih =>
    cases outward <;> simp [forestHistoryLinkQueries,forestPairValues,ih]

private theorem forestValueParent {n h : ℕ} (x y : HeightNode (Fin n) h) :
    y.val.map Fin.val = (x.val.map Fin.val).dropLast ↔ y = heightParent x := by
  rw [← List.map_dropLast]
  change y.val.map Fin.val = (heightParent x).val.map Fin.val ↔ y = heightParent x
  have injective : Function.Injective (List.map (Fin.val : Fin n → ℕ)) :=
    List.map_injective_iff.mpr Fin.val_injective
  constructor
  · intro equal
    exact Subtype.ext (injective equal)
  · intro equal
    rw [equal]

private theorem forestValueRoot {n h : ℕ} (x : HeightNode (Fin n) h) :
    x.val = [] ↔ x = heightRoot := by
  constructor
  · intro values
    exact Subtype.ext values
  · rintro rfl
    rfl

private theorem forestNumericLinkQueries_eq {n h : ℕ} (a b : HeightForestVertex (Fin n) h) :
    forestNumericLinkQueries (heightForestRoot a).val (heightForestRoot b).val (heightForestSide a)
      (heightForestSide b) ((heightForestHistory a).val.map Fin.val) ((heightForestHistory b).val.map Fin.val) =
      (forestMetricLinkQueries (a,b)).map (List.map forestPairValues) := by
  simp only [forestNumericLinkQueries,forestMetricLinkQueries,Fin.val_inj,forestValueParent,ne_eq,List.map_eq_nil_iff,
    forestValueRoot]
  split
  · split
    · simp only [Option.map_some,forestHistoryLinkQueries_values]
    · split
      · simp only [Option.map_some,forestHistoryLinkQueries_values]
      · split <;> rfl
  · rfl

/-- The numeric history queries agree exactly with the original typed forest candidates. -/
theorem steinerForestFieldsArcQueries_index {n h : ℕ} (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    let left := steinerForestRankFields n h (steinerForestNetworkIndex n h arc.1).val
    let right := steinerForestRankFields n h (steinerForestNetworkIndex n h arc.2).val
    steinerForestFieldsArcQueries left right =
      (forestMetricArcQueries arc).map (List.map fun edge => (edge.1.val,edge.2.val)) := by
  dsimp only
  rw [steinerForestRankFields_index,steinerForestRankFields_index]
  simp only [steinerForestFieldsArcQueries,forestMetricArcQueries]
  have castZero (v : Fin 3) : v.val = 0 ↔ v = 0 := by
    change v.val = (0 : Fin 3).val ↔ v = 0
    exact Fin.val_inj
  simp only [castZero]
  split
  · exact forestNumericLinkQueries_eq _ _
  · rfl

/-- The final numeric price query is the original directed endpoint pair. -/
theorem steinerForestFieldsArcEndpoints_index {n h : ℕ} (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    let left := steinerForestRankFields n h (steinerForestNetworkIndex n h arc.1).val
    let right := steinerForestRankFields n h (steinerForestNetworkIndex n h arc.2).val
    steinerForestFieldsArcEndpoints left right =
      ((forestMetricArcEndpoints arc).1.val,(forestMetricArcEndpoints arc).2.val) := by
  simp only [steinerForestFieldsArcEndpoints,steinerForestRankFields_originalLabel]
  rfl

/-- The directed history checks are followed by one final price lookup. -/
structure SteinerForestArcQueryFrame where
  history : List (ℕ × ℕ)
  price : ℕ × ℕ
  deriving DecidableEq, Repr

/-- A structural forest arc returns its exact original-graph query frame. -/
def steinerForestFieldsArcQueryFrame (left right : SteinerForestRankFields) : Option SteinerForestArcQueryFrame :=
  (steinerForestFieldsArcQueries left right).map fun checks =>
    ⟨checks,steinerForestFieldsArcEndpoints left right⟩

/-- Decode a pair of finite forest ranks and select its original directed queries. -/
def steinerForestRankArcQueryFrame (n h left right : ℕ) : Option SteinerForestArcQueryFrame :=
  steinerForestFieldsArcQueryFrame (steinerForestRankFields n h left) (steinerForestRankFields n h right)

/-- Every pair of bounded ranks gives exactly the query frame of its typed forest arc. -/
theorem steinerForestRankArcQueryFrame_index {n h : ℕ} (left right : Fin (steinerForestNetworkSize n h)) :
    let arc := ((steinerForestNetworkIndex n h).symm left,(steinerForestNetworkIndex n h).symm right)
    steinerForestRankArcQueryFrame n h left.val right.val =
      (forestMetricArcQueries arc).map fun checks =>
        ⟨checks.map fun edge => (edge.1.val,edge.2.val),
          ((forestMetricArcEndpoints arc).1.val,(forestMetricArcEndpoints arc).2.val)⟩ := by
  let arc := ((steinerForestNetworkIndex n h).symm left,(steinerForestNetworkIndex n h).symm right)
  have queries := steinerForestFieldsArcQueries_index arc
  have finalHop := steinerForestFieldsArcEndpoints_index arc
  dsimp only [arc] at queries finalHop
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at queries finalHop
  change steinerForestFieldsArcQueryFrame (steinerForestRankFields n h left.val) (steinerForestRankFields n h right.val) = _
  rw [steinerForestFieldsArcQueryFrame,queries,finalHop]
  cases forestMetricArcQueries arc <;> rfl

/-- Each selected query uses original vertices and the frame has at most one history check per level. -/
theorem steinerForestRankArcQueryFrame_bounds {n h : ℕ} (left right : Fin (steinerForestNetworkSize n h))
    {frame : SteinerForestArcQueryFrame} (selected : steinerForestRankArcQueryFrame n h left.val right.val = some frame) :
    frame.history.length ≤ h ∧ frame.price.1 < n ∧ frame.price.2 < n ∧
      ∀ edge ∈ frame.history, edge.1 < n ∧ edge.2 < n := by
  let arc := ((steinerForestNetworkIndex n h).symm left,(steinerForestNetworkIndex n h).symm right)
  have typed := steinerForestRankArcQueryFrame_index left right
  change steinerForestRankArcQueryFrame n h left.val right.val = (forestMetricArcQueries arc).map _ at typed
  rw [typed] at selected
  cases actual : forestMetricArcQueries arc with
  | none =>
    simp [actual] at selected
  | some queries =>
    rw [actual,Option.map_some] at selected
    have fields := Option.some.inj selected
    subst frame
    refine ⟨?_,(forestMetricArcEndpoints arc).1.isLt,(forestMetricArcEndpoints arc).2.isLt,?_⟩
    · rw [List.length_map]
      exact forestMetricArcQueries_length_le arc actual
    · intro edge present
      obtain ⟨query,_,rfl⟩ := List.mem_map.mp present
      exact ⟨query.1.isLt,query.2.isLt⟩

/-- The decoded record at an original vertex's canonical rank. -/
abbrev steinerForestRankFieldsAt {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) : SteinerForestRankFields :=
  steinerForestRankFields n h (steinerForestNetworkIndex n h vertex).val

private theorem steinerForestRankFieldsAt_injective {n h : ℕ} :
    Function.Injective (steinerForestRankFieldsAt (n := n) (h := h)) := by
  intro u v same
  change steinerForestRankFields n h (steinerForestNetworkIndex n h u).val =
    steinerForestRankFields n h (steinerForestNetworkIndex n h v).val at same
  rw [steinerForestRankFields_index,steinerForestRankFields_index] at same
  let left := (ofLex u).2
  let right := (ofLex v).2
  have layer : (ofLex u).1 = (ofLex v).1 := Fin.ext (congrArg SteinerForestRankFields.layer same)
  have root : heightForestRoot left = heightForestRoot right := Fin.ext (congrArg SteinerForestRankFields.root same)
  have side : heightForestSide left = heightForestSide right := congrArg SteinerForestRankFields.outward same
  have injective : Function.Injective (List.map (Fin.val : Fin n → ℕ)) :=
    List.map_injective_iff.mpr Fin.val_injective
  have history : heightForestHistory left = heightForestHistory right :=
    Subtype.ext (injective (congrArg SteinerForestRankFields.history same))
  have bodies : left = right := ofLex.injective (Prod.ext root (ofLex.injective (Prod.ext side history)))
  exact ofLex.injective (Prod.ext layer bodies)

private theorem steinerForestRankFieldsAt_copyLayer {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) :
    (steinerForestRankFieldsAt vertex).layer = 0 ↔ (ofLex vertex).1 = 0 := by
  unfold steinerForestRankFieldsAt
  rw [steinerForestRankFields_index]
  change (ofLex vertex).1.val = (0 : Fin 3).val ↔ (ofLex vertex).1 = 0
  exact Fin.val_inj

/-- Recognize an entry arc for the current request using the decoded tags and source leaf. -/
def steinerForestFieldsEntry (h terminal : ℕ) (left right : SteinerForestRankFields) : Prop :=
  left = ⟨1,terminal,false,[]⟩ ∧ right.layer = 0 ∧ right.outward = false ∧
    right.history.length = h ∧ right.originalLabel = terminal

/-- Recognize an exit arc for the current request using the decoded sink leaf and tags. -/
def steinerForestFieldsExit (h terminal : ℕ) (left right : SteinerForestRankFields) : Prop :=
  right = ⟨2,terminal,true,[]⟩ ∧ left.layer = 0 ∧ left.outward = true ∧
    left.history.length = h ∧ left.originalLabel = terminal

instance (h terminal : ℕ) (left right : SteinerForestRankFields) :
    Decidable (steinerForestFieldsEntry h terminal left right) := by
  unfold steinerForestFieldsEntry
  infer_instance

/-- The decoded entry test gives exactly the genuine source attachments for the given request. -/
theorem steinerForestFieldsEntry_index {n h : ℕ} (source : Fin n)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    arc ∈ forestNetworkEntries source ↔
      steinerForestFieldsEntry h source.val (steinerForestRankFieldsAt arc.1) (steinerForestRankFieldsAt arc.2) := by
  have tag : steinerForestRankFieldsAt (forestNetworkSource (height := h) source) = ⟨1,source.val,false,[]⟩ :=
    steinerForestRankFields_index (forestNetworkSource source)
  have leaf := steinerForestRankFields_leaf arc.2 source false
  change sourceLeaf source (ofLex arc.2).2 ↔
    (steinerForestRankFieldsAt arc.2).outward = false ∧ (steinerForestRankFieldsAt arc.2).history.length = h ∧
      (steinerForestRankFieldsAt arc.2).originalLabel = source.val at leaf
  unfold steinerForestFieldsEntry
  rw [← tag,steinerForestRankFieldsAt_injective.eq_iff,steinerForestRankFieldsAt_copyLayer,← leaf]
  constructor
  · intro present
    obtain ⟨vertex,member,equal⟩ := Finset.mem_image.mp present
    have qualifies := (Finset.mem_filter.mp member).2
    subst arc
    exact ⟨rfl,rfl,qualifies⟩
  · rintro ⟨tagged,copied,qualifies⟩
    refine Finset.mem_image.mpr ⟨(ofLex arc.2).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,qualifies⟩,?_⟩
    apply Prod.ext tagged.symm
    change toLex (0,(ofLex arc.2).2) = arc.2
    rw [← copied]
    rfl

instance (h terminal : ℕ) (left right : SteinerForestRankFields) :
    Decidable (steinerForestFieldsExit h terminal left right) := by
  unfold steinerForestFieldsExit
  infer_instance

/-- The decoded exit test gives exactly the genuine sink attachments for the given request. -/
theorem steinerForestFieldsExit_index {n h : ℕ} (sink : Fin n)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    arc ∈ forestNetworkExits sink ↔
      steinerForestFieldsExit h sink.val (steinerForestRankFieldsAt arc.1) (steinerForestRankFieldsAt arc.2) := by
  have tag : steinerForestRankFieldsAt (forestNetworkSink (height := h) sink) = ⟨2,sink.val,true,[]⟩ :=
    steinerForestRankFields_index (forestNetworkSink sink)
  have leaf := steinerForestRankFields_leaf arc.1 sink true
  change sinkLeaf sink (ofLex arc.1).2 ↔
    (steinerForestRankFieldsAt arc.1).outward = true ∧ (steinerForestRankFieldsAt arc.1).history.length = h ∧
      (steinerForestRankFieldsAt arc.1).originalLabel = sink.val at leaf
  unfold steinerForestFieldsExit
  rw [← tag,steinerForestRankFieldsAt_injective.eq_iff,steinerForestRankFieldsAt_copyLayer,← leaf]
  constructor
  · intro present
    obtain ⟨vertex,member,equal⟩ := Finset.mem_image.mp present
    have qualifies := (Finset.mem_filter.mp member).2
    subst arc
    exact ⟨rfl,rfl,qualifies⟩
  · rintro ⟨tagged,copied,qualifies⟩
    refine Finset.mem_image.mpr ⟨(ofLex arc.1).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,qualifies⟩,?_⟩
    apply Prod.ext _ tagged.symm
    change toLex (0,(ofLex arc.1).2) = arc.1
    rw [← copied]
    rfl

/-- The last history check is the price query. The empty history uses the root twice. -/
def steinerForestHistoryFinalQuery (root : ℕ) (queries : List (ℕ × ℕ)) : ℕ × ℕ :=
  queries.getLastD (root,root)

private theorem forestHistoryLastStep (outward : Bool) (root : ℕ) (before : List ℕ) (last : ℕ) :
    (forestHistoryLinkQueries outward root (before++[last])).getLast? =
      some (if outward then (before.getLastD root,last) else (last,before.getLastD root)) := by
  induction before generalizing root with
  | nil => cases outward <;> rfl
  | cons label before ih =>
    have tail := ih label
    have live : forestHistoryLinkQueries outward label (before++[last]) ≠ [] := by
      intro empty
      rw [empty] at tail
      cases tail
    change ((if outward then (root,label) else (label,root)) ::
      forestHistoryLinkQueries outward label (before++[last])).getLast? = _
    rw [List.getLast?_cons_of_ne_nil live,tail,List.getLastD_cons]

private theorem forestHistoryPriceStep (outward : Bool) (root : ℕ) (parent child : List ℕ)
    (nonempty : child ≠ []) (shorter : parent = child.dropLast) :
    steinerForestHistoryFinalQuery root (forestHistoryLinkQueries outward root child) =
      if outward then (parent.getLastD root,child.getLastD root) else (child.getLastD root,parent.getLastD root) := by
  have last := forestHistoryLastStep outward root child.dropLast (child.getLast nonempty)
  rw [List.dropLast_append_getLast nonempty] at last
  have label : child.getLastD root = child.getLast nonempty := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast nonempty,Option.getD_some]
  unfold steinerForestHistoryFinalQuery
  rw [List.getLastD_eq_getLast?,last,Option.getD_some,shorter,label]

/-- A selected numeric forest frame can recover its exact price endpoints from the query rows. -/
theorem steinerForestFieldsArcQueryFrame_price {left right : SteinerForestRankFields} {frame : SteinerForestArcQueryFrame}
    (selected : steinerForestFieldsArcQueryFrame left right = some frame) :
    frame.price = steinerForestHistoryFinalQuery left.root frame.history := by
  unfold steinerForestFieldsArcQueryFrame steinerForestFieldsArcQueries at selected
  split at selected
  · unfold forestNumericLinkQueries at selected
    split at selected
    · rename_i root
      split at selected
      · rename_i inward
        have fields := Option.some.inj selected
        subst frame
        rw [forestHistoryPriceStep false left.root right.history left.history inward.2.2.1 inward.2.2.2]
        simp [steinerForestFieldsArcEndpoints,SteinerForestRankFields.originalLabel,root]
      · split at selected
        · rename_i outward
          have fields := Option.some.inj selected
          subst frame
          rw [forestHistoryPriceStep true left.root left.history right.history outward.2.2.1 outward.2.2.2]
          simp [steinerForestFieldsArcEndpoints,SteinerForestRankFields.originalLabel,root]
        · split at selected
          · rename_i bridge
            have fields := Option.some.inj selected
            subst frame
            simp [steinerForestFieldsArcEndpoints,SteinerForestRankFields.originalLabel,steinerForestHistoryFinalQuery,
              bridge.2.2.1,bridge.2.2.2,root]
          · simp at selected
    · simp at selected
  · simp at selected

private theorem forestShape_child_map {A : Type} (parent child : List ℕ) (answer : A) :
    (steinerHistoryChildLabel parent child).map (fun _ => answer) =
      if child ≠ [] ∧ parent = child.dropLast then some answer else none := by
  by_cases live : child = []
  · subst child
    by_cases empty : parent = [] <;> simp [steinerHistoryChildLabel,empty]
  · by_cases parentEq : parent = child.dropLast
    · have tail := List.getLast?_eq_some_getLast live
      simp [steinerHistoryChildLabel,live,parentEq,tail]
    · simp [steinerHistoryChildLabel,live,parentEq,Ne.symm parentEq]

/-- The validated path generates exactly the directed query rows of the decoded forest arc. -/
theorem steinerForestFieldsArcPath_queries (left right : SteinerForestRankFields) :
    (steinerForestFieldsArcPath left right).map (fun path => forestHistoryLinkQueries path.1 path.2.1 path.2.2) =
      steinerForestFieldsArcQueries left right := by
  rcases left with ⟨lLayer,lRoot,lSide,lHistory⟩
  rcases right with ⟨rLayer,rRoot,rSide,rHistory⟩
  by_cases leftZero : lLayer = 0
  · subst lLayer
    by_cases rightZero : rLayer = 0
    · subst rLayer
      by_cases shared : lRoot = rRoot
      · subst rRoot
        simp only [steinerForestFieldsArcPath,steinerForestArcHeader,eq_self,and_self,ite_true]
        cases lSide <;> cases rSide
        · change ((steinerHistoryChildLabel rHistory lHistory).map (fun _ => (false,lRoot,lHistory))).map
            (fun path => forestHistoryLinkQueries path.1 path.2.1 path.2.2) = _
          rw [Option.map_map]
          simpa [steinerForestFieldsArcQueries,forestNumericLinkQueries,Function.comp_def] using
            forestShape_child_map rHistory lHistory (forestHistoryLinkQueries false lRoot lHistory)
        · change (if lHistory = [] ∧ rHistory = [] then some (false,lRoot,[]) else none).map
            (fun path => forestHistoryLinkQueries path.1 path.2.1 path.2.2) = _
          by_cases empty : lHistory = [] ∧ rHistory = [] <;>
            simp [steinerForestFieldsArcQueries,forestNumericLinkQueries,empty,forestHistoryLinkQueries]
        · change none = _
          simp [steinerForestFieldsArcQueries,forestNumericLinkQueries]
        · change ((steinerHistoryChildLabel lHistory rHistory).map (fun _ => (true,lRoot,rHistory))).map
            (fun path => forestHistoryLinkQueries path.1 path.2.1 path.2.2) = _
          rw [Option.map_map]
          simpa [steinerForestFieldsArcQueries,forestNumericLinkQueries,Function.comp_def] using
            forestShape_child_map lHistory rHistory (forestHistoryLinkQueries true lRoot rHistory)
      · simp [steinerForestFieldsArcPath,steinerForestArcHeader,steinerForestFieldsArcQueries,forestNumericLinkQueries,shared]
    · simp [steinerForestFieldsArcPath,steinerForestArcHeader,steinerForestFieldsArcQueries,rightZero]
  · simp [steinerForestFieldsArcPath,steinerForestArcHeader,steinerForestFieldsArcQueries,leftZero]

/-- The validated path retains the common original root. -/
theorem steinerForestFieldsArcPath_root {left right : SteinerForestRankFields} {path : Bool × ℕ × List ℕ}
    (selected : steinerForestFieldsArcPath left right = some path) : path.2.1 = left.root := by
  obtain ⟨header,matched,chosen⟩ := Option.bind_eq_some_iff.mp selected
  have shared : header.root = left.root := by
    unfold steinerForestArcHeader at matched
    split at matched
    · obtain ⟨kind,_,rfl⟩ := Option.map_eq_some_iff.mp matched
      cases kind <;> rfl
    · contradiction
  rw [← shared]
  rcases header with ⟨kind,root,first,second⟩
  cases kind with
  | inward =>
    change (steinerHistoryChildLabel first second).map (fun _ => (false,root,second)) = some path at chosen
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp chosen
    rfl
  | outward =>
    change (steinerHistoryChildLabel first second).map (fun _ => (true,root,second)) = some path at chosen
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp chosen
    rfl
  | bridge =>
    change (if first = [] ∧ second = [] then some (false,root,[]) else none) = some path at chosen
    split at chosen
    · obtain rfl := Option.some.inj chosen
      rfl
    · contradiction

/-- The accepted path and its final directed lookup recover the complete typed query frame. -/
theorem steinerForestFieldsArcPath_queryFrame (left right : SteinerForestRankFields) :
    (steinerForestFieldsArcPath left right).map (fun path =>
      let rows := forestHistoryLinkQueries path.1 path.2.1 path.2.2
      (⟨rows,steinerForestHistoryFinalQuery path.2.1 rows⟩ : SteinerForestArcQueryFrame)) =
        steinerForestFieldsArcQueryFrame left right := by
  have queries := steinerForestFieldsArcPath_queries left right
  cases chosen : steinerForestFieldsArcPath left right with
  | none =>
    simp only [chosen,Option.map_none] at queries ⊢
    simp only [steinerForestFieldsArcQueryFrame,← queries,Option.map_none]
  | some path =>
    let rows := forestHistoryLinkQueries path.1 path.2.1 path.2.2
    have frame : steinerForestFieldsArcQueryFrame left right =
        some ⟨rows,steinerForestFieldsArcEndpoints left right⟩ := by
      rw [steinerForestFieldsArcQueryFrame,← queries,chosen]
      rfl
    have price := steinerForestFieldsArcQueryFrame_price frame
    rw [frame]
    change some (⟨rows,steinerForestHistoryFinalQuery path.2.1 rows⟩ : SteinerForestArcQueryFrame) =
      some ⟨rows,steinerForestFieldsArcEndpoints left right⟩
    change steinerForestFieldsArcEndpoints left right = steinerForestHistoryFinalQuery left.root rows at price
    rw [steinerForestFieldsArcPath_root chosen,← price]

end OnlineReachabilityPreservers
