import OnlineReachabilityPreservers.SteinerUnaryForestRankedTierMachine
import OnlineReachabilityPreservers.SteinerEarlyCoordinateRankWork

/-! Compute canonical forest and seed addresses while scanning the prefixes of one history. -/

namespace OnlineReachabilityPreservers

private theorem steinerEmptyHistoryRank {V : Type*} {n h : ℕ} (vertices : V ≃ Fin n)
    (bound : ([] : List V).length ≤ h) : (heightNodeLexIndex vertices h ⟨[],bound⟩).val = 0 := by
  cases h <;> rfl

/-- Appending the next history label changes the rank by its remaining block offset and one. -/
theorem steinerHistoryPrefixRank_succ {V : Type*} {n h : ℕ} (vertices : V ≃ Fin n)
    (node : HeightNode V h) (depth : ℕ) (before : depth < node.val.length) :
    (heightNodeLexIndex vertices h (steinerHeightNodePrefix node (depth+1))).val =
      (heightNodeLexIndex vertices h (steinerHeightNodePrefix node depth)).val +
        (vertices node.val[depth]).val*heightLexBlockCount n (h-depth-1)+1 := by
  induction h generalizing depth with
  | zero => have bound := node.property; omega
  | succ h ih =>
    rcases node with ⟨value,bound⟩
    cases value with
    | nil => simp at before
    | cons head rest =>
      let tail : HeightNode V h := ⟨rest,Nat.le_of_succ_le_succ bound⟩
      have splitRank (d : ℕ) :
          (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ (d+1))).val =
            (vertices head).val*heightLexBlockCount n h+
              (heightNodeLexIndex vertices h (steinerHeightNodePrefix tail d)).val+1 := by
        have takeFits : (head::rest.take d).length ≤ h+1 := Nat.succ_le_succ (steinerHeightNodePrefix tail d).property
        exact heightNodeLex_cons vertices head (rest.take d) takeFits
      cases depth with
      | zero =>
        change (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ 1)).val =
          (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ 0)).val+
            (vertices head).val*heightLexBlockCount n (h+1-0-1)+1
        rw [splitRank 0]
        have root : (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ 0)).val = 0 := rfl
        have tailRoot : (heightNodeLexIndex vertices h (steinerHeightNodePrefix tail 0)).val = 0 :=
          steinerEmptyHistoryRank vertices _
        rw [root,tailRoot,Nat.sub_zero,Nat.add_sub_cancel]
        simp
      | succ depth =>
        have more : depth < tail.val.length := Nat.lt_of_succ_lt_succ before
        change (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ (depth+1+1))).val =
          (heightNodeLexIndex vertices (h+1) (steinerHeightNodePrefix ⟨head::rest,bound⟩ (depth+1))).val+
            (vertices tail.val[depth]).val*heightLexBlockCount n (h+1-(depth+1)-1)+1
        rw [splitRank (depth+1),splitRank depth,ih tail depth more]
        rw [show h+1-(depth+1)-1 = h-depth-1 by omega]
        omega

/-- At a tree prefix the parent is precisely the previous prefix. -/
theorem steinerHeightParent_prefix_succ {V : Type*} {h : ℕ} (node : HeightNode V h)
    (depth : ℕ) (fits : depth < node.val.length) :
    heightParent (steinerHeightNodePrefix node (depth+1)) = steinerHeightNodePrefix node depth := by
  apply Subtype.ext
  change (node.val.take (depth+1)).dropLast = node.val.take depth
  rw [List.dropLast_eq_take,List.length_take,List.take_take]
  congr 1
  omega

/-- A copied edge’s capacity address and the rank of its child history. -/
structure SteinerForestAncestorAddress where
  row : ℕ
  column : ℕ
  historyRank : ℕ
  deriving DecidableEq

/-- Copied tree vertices use the root and direction offset with no terminal-layer offset. -/
def steinerForestCopyRankOffset (vertices height root : ℕ) (side : Bool) : ℕ :=
  let block := heightLexBlockCount vertices height
  block*(if side then 1 else 0)+(2*block)*root

private theorem steinerForestCopyRank_value {n h : ℕ} (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) :
    (steinerForestNetworkIndex n h (forestNetworkCopy (heightCopy root side node))).val =
      steinerForestCopyRankOffset n h root.val side+(heightNodeLexIndex (Equiv.refl (Fin n)) h node).val := by
  rw [steinerForestNetworkIndex_value]
  let block := heightLexBlockCount n h
  let rank := (heightNodeLexIndex (Equiv.refl (Fin n)) h node).val
  change rank+block*(if side then 1 else 0)+(2*block)*root.val+(n*(2*block))*0 =
    block*(if side then 1 else 0)+(2*block)*root.val+rank
  rw [Nat.mul_zero,Nat.add_zero]
  ac_rfl

/-- The incoming tree leg orders the child before its parent and the outgoing leg reverses this pair. -/
def steinerForestAncestorAddress (offset : ℕ) (side : Bool) (parent child : ℕ) : SteinerForestAncestorAddress :=
  if side then ⟨offset+parent,offset+child,child⟩ else ⟨offset+child,offset+parent,child⟩

/-- The arithmetic address is the canonical copied leg edge at a nonroot prefix. -/
theorem steinerForestAncestorAddress_prefix {n h : ℕ} (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) (depth : ℕ) (fits : depth < node.val.length) :
    let ranks := heightNodeLexIndex (Equiv.refl (Fin n)) h
    let point := steinerHeightNodePrefix node (depth+1)
    let network := steinerForestNetworkIndex n h
    let key := (network.prodCongr network) (forestNetworkCopy.prodMap forestNetworkCopy (heightForestLegArc root side point))
    steinerForestAncestorAddress (steinerForestCopyRankOffset n h root.val side) side
      (ranks (steinerHeightNodePrefix node depth)).val (ranks point).val =
      ⟨key.1.val,key.2.val,(ranks point).val⟩ := by
  dsimp only
  cases side <;>
    simp only [steinerForestAncestorAddress,Bool.false_eq_true,ite_false,ite_true,heightForestLegArc,
      Function.Embedding.coe_prodMap,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,steinerForestCopyRank_value,
      steinerHeightParent_prefix_succ node depth fits]

private def steinerForestAncestorAddressLoop (vertices offset : ℕ) (side : Bool) :
    ℕ → ℕ → List ℕ → List SteinerForestAncestorAddress
  | _, _, [] => []
  | remaining, parent, label::tail =>
    let child := parent+label*heightLexBlockCount vertices (remaining-1)+1
    steinerForestAncestorAddress offset side parent child :: steinerForestAncestorAddressLoop vertices offset side
      (remaining-1) child tail

/-- One forward pass over the original labels computes all copied tree addresses. -/
def steinerForestAncestorAddresses {n h : ℕ} (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) : List SteinerForestAncestorAddress :=
  steinerForestAncestorAddressLoop n (steinerForestCopyRankOffset n h root.val side) side h 0 (node.val.map Fin.val)

private theorem steinerForestAncestorAddressLoop_length (n offset : ℕ) (side : Bool) (remaining parent : ℕ)
    (labels : List ℕ) : (steinerForestAncestorAddressLoop n offset side remaining parent labels).length = labels.length := by
  induction labels generalizing remaining parent with
  | nil => rfl
  | cons head rest ih =>
    simp only [steinerForestAncestorAddressLoop,List.length_cons,ih]

/-- There is one copied edge address and one child rank for every nonroot prefix. -/
theorem steinerForestAncestorAddresses_length {n h : ℕ} (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) : (steinerForestAncestorAddresses root side node).length = node.val.length := by
  simp only [steinerForestAncestorAddresses,steinerForestAncestorAddressLoop_length,List.length_map]

private theorem steinerForestAncestorAddressLoop_get {n h : ℕ} (offset : ℕ) (side : Bool)
    (node : HeightNode (Fin n) h) (start index : ℕ) (fits : start+index < node.val.length) :
    let rank := fun depth => (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node depth)).val
    (steinerForestAncestorAddressLoop n offset side (h-start) (rank start) ((node.val.drop start).map Fin.val))[index]? =
      some (steinerForestAncestorAddress offset side (rank (start+index)) (rank (start+index+1))) := by
  let rank := fun depth => (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node depth)).val
  induction index generalizing start with
  | zero =>
    have available : start < node.val.length := by omega
    have next : rank (start+1) = rank start + node.val[start].val*heightLexBlockCount n (h-start-1)+1 :=
      steinerHistoryPrefixRank_succ (Equiv.refl (Fin n)) node start available
    change (steinerForestAncestorAddressLoop n offset side (h-start) (rank start) ((node.val.drop start).map Fin.val))[0]? = _
    rw [List.drop_eq_getElem_cons available,List.map_cons,steinerForestAncestorAddressLoop,← next]
    rfl
  | succ index ih =>
    have available : start < node.val.length := by omega
    have next : rank (start+1) = rank start + node.val[start].val*heightLexBlockCount n (h-start-1)+1 :=
      steinerHistoryPrefixRank_succ (Equiv.refl (Fin n)) node start available
    change (steinerForestAncestorAddressLoop n offset side (h-start) (rank start) ((node.val.drop start).map Fin.val))[index+1]? = _
    rw [List.drop_eq_getElem_cons available,List.map_cons,steinerForestAncestorAddressLoop,← next,List.getElem?_cons_succ]
    rw [show h-start-1 = h-(start+1) by omega]
    have shorter := ih (start+1) (by omega)
    have sameDepth : start+1+index = start+(index+1) := by omega
    rw [sameDepth] at shorter
    exact shorter

/-- The forward scan gives both canonical ranks and the seed history rank at the exact depth. -/
theorem steinerForestAncestorAddresses_getElem? {n h : ℕ} (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) (depth : ℕ) (fits : depth < node.val.length) :
    let point := steinerHeightNodePrefix node (depth+1)
    let network := steinerForestNetworkIndex n h
    let key := (network.prodCongr network) (forestNetworkCopy.prodMap forestNetworkCopy (heightForestLegArc root side point))
    (steinerForestAncestorAddresses root side node)[depth]? =
      some ⟨key.1.val,key.2.val,(heightNodeLexIndex (Equiv.refl (Fin n)) h point).val⟩ := by
  let offset := steinerForestCopyRankOffset n h root.val side
  have rootRank : (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node 0)).val = 0 :=
    steinerEmptyHistoryRank (Equiv.refl (Fin n)) _
  have scan := steinerForestAncestorAddressLoop_get offset side node 0 depth (by omega)
  change (steinerForestAncestorAddressLoop n offset side (h-0)
    ((heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node 0)).val)
    ((node.val.drop 0).map Fin.val))[depth]? = _ at scan
  rw [rootRank,Nat.sub_zero,List.drop_zero] at scan
  simp only [Nat.zero_add] at scan
  rw [steinerForestAncestorAddresses,scan]
  exact congrArg some (steinerForestAncestorAddress_prefix root side node depth fits)

/-- A root draw is the first test in the block for a trial, root, and tier. -/
def steinerForestTierSeedBase (vertices height width trial root tier : ℕ) : ℕ :=
  let tests := 2*heightLexBlockCount vertices height+1
  (((trial*vertices+root)*width)+tier)*tests

/-- The side and child history rank give the corresponding nonroot draw address. -/
def steinerForestAncestorSeedAddress (vertices height base : ℕ) (side : Bool) (rank : ℕ) : ℕ :=
  base+1+heightLexBlockCount vertices height*(if side then 1 else 0)+rank

private theorem steinerForestTierSeedBase_assoc (vertices height width trial root tier : ℕ) :
    steinerForestTierSeedBase vertices height width trial root tier =
      let tests := 2*heightLexBlockCount vertices height+1
      tests*tier+(width*tests)*root+(vertices*(width*tests))*trial := by
  unfold steinerForestTierSeedBase
  ring

/-- The root block offset is the exact position in the original seed field. -/
theorem steinerForestTierSeedBase_eq {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1)) :
    steinerForestTierSeedBase n h ((forestScale G h).log2+1) trial.val root.val tier.val =
      (finSteinerEarlyCoordinatePositionWithWordWork G h ((forestScale G h).log2+1) rfl (trial,root,tier,none)).1.val := by
  let width := (forestScale G h).log2+1
  have counts := (heightLexBlockCountWithWordWork_spec n h).1
  change (heightLexBlockCountWithWordWork n h).1 = heightLexBlockCount n h at counts
  change _ = (steinerEarlyCoordinateRankWithWordWork n width (fun v : Fin n => (v.val,1)) (G := G) (height := h)
    (trial,root,tier,none)).1
  rw [steinerEarlyCoordinateRankWithWordWork]
  dsimp only
  rw [counts,steinerForestTierSeedBase_assoc]
  let tests := 2*heightLexBlockCount n h+1
  change tests*tier.val+(width*tests)*root.val+(n*(width*tests))*trial.val =
    0+tests*tier.val+(width*tests)*root.val+(n*(width*tests))*trial.val
  rw [Nat.zero_add]

/-- The forward child rank addresses the exact original history draw on the given side. -/
theorem steinerForestAncestorSeedAddress_eq {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    steinerForestAncestorSeedAddress n h (steinerForestTierSeedBase n h ((forestScale G h).log2+1)
      trial.val root.val tier.val) side (heightNodeLexIndex (Equiv.refl (Fin n)) h node).val =
      (finSteinerEarlyCoordinatePositionWithWordWork G h ((forestScale G h).log2+1) rfl (trial,root,tier,some (side,node))).1.val := by
  let width := (forestScale G h).log2+1
  have counts := (heightLexBlockCountWithWordWork_spec n h).1
  change (heightLexBlockCountWithWordWork n h).1 = heightLexBlockCount n h at counts
  have history := (heightNodeRankWithWordWork_spec (Equiv.refl (Fin n)) (fun v : Fin n => (v.val,1)) 1
    (fun _ => rfl) (fun _ => le_rfl) h node).1
  change (heightNodeRankWithWordWork n (fun v : Fin n => (v.val,1)) h node).1 =
    (heightNodeLexIndex (Equiv.refl (Fin n)) h node).val at history
  change _ = (steinerEarlyCoordinateRankWithWordWork n width (fun v : Fin n => (v.val,1)) (G := G) (height := h)
    (trial,root,tier,some (side,node))).1
  rw [steinerEarlyCoordinateRankWithWordWork]
  let count := (heightLexBlockCountWithWordWork n h).1
  change _ = ((heightNodeRankWithWordWork n (fun v : Fin n => (v.val,1)) h node).1+count*(finTwoEquiv.symm side).val+1)+
    (2*count+1)*tier.val+(width*(2*count+1))*root.val+(n*(width*(2*count+1)))*trial.val
  rw [history,steinerForestAncestorSeedAddress,steinerForestTierSeedBase_assoc]
  have exactCount : count = heightLexBlockCount n h := counts
  have exactSide : (finTwoEquiv.symm side).val = if side then 1 else 0 := by cases side <;> rfl
  rw [exactCount,exactSide]
  unfold width
  ring

private def steinerForestIndexedSeedBits {n : ℕ} {G : Arcs (Fin n)} {h : ℕ}
    (words : IndexedEarlySeedWords G h) (index : ℕ) : List Bool :=
  if fits : index < Fintype.card (EarlySeedCoordinate G h) then (words ⟨index,fits⟩).val.bits else []

private theorem steinerForestIndexedSeedBits_at {n : ℕ} {G : Arcs (Fin n)} {h : ℕ}
    (words : IndexedEarlySeedWords G h) (index : Fin (Fintype.card (EarlySeedCoordinate G h))) :
    steinerForestIndexedSeedBits words index.val = (words index).val.bits := by
  rw [steinerForestIndexedSeedBits,dite_eq_left index.isLt]

/-- Read the root coin and ordered history coins from the exact original indexed seed field. -/
def steinerForestRankedTierInputFromWords {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (words : IndexedEarlySeedWords G h) : SteinerForestRankedTierInput :=
  let width := (forestScale G h).log2+1
  let base := steinerForestTierSeedBase n h width trial.val root.val tier.val
  let draws := (steinerForestAncestorAddresses root side node).map fun address =>
    let slot := steinerForestAncestorSeedAddress n h base side address.historyRank
    ⟨address.row,address.column,steinerForestIndexedSeedBits words slot⟩
  ⟨width,tier.val,tier.val+1,steinerForestIndexedSeedBits words base,draws⟩

/-- The forward addresses and seed reads give exactly the ranked tier input for the original sampled leg. -/
theorem steinerForestRankedTierInputFromWords_eq {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (words : IndexedEarlySeedWords graph.toFinset h) :
    let G := graph.toFinset
    let position := fun key => (finSteinerEarlyCoordinatePositionWithWordWork G h ((forestScale G h).log2+1) rfl key).1
    let sample : ForestRootSample (Fin n) h (forestScale G h) :=
      (words (position (trial,root,tier,none)),fun part point => words (position (trial,root,tier,some (part,point))))
    steinerForestRankedTierInputFromWords h G trial root tier side node words =
      steinerForestRankedTierInput h graph root side node tier sample := by
  let G := graph.toFinset
  let width := (forestScale G h).log2+1
  let position := fun key => (finSteinerEarlyCoordinatePositionWithWordWork G h width rfl key).1
  let base := steinerForestTierSeedBase n h width trial.val root.val tier.val
  let ranked := steinerForestAncestorAddresses root side node
  let request (address : SteinerForestAncestorAddress) : SteinerRankedHistoryDraw :=
    ⟨address.row,address.column,steinerForestIndexedSeedBits words
      (steinerForestAncestorSeedAddress n h base side address.historyRank)⟩
  change SteinerForestRankedTierInput.mk width tier.val (tier.val+1) (steinerForestIndexedSeedBits words base) (ranked.map request) =
    ⟨width,tier.val,tier.val+1,(words (position (trial,root,tier,none))).val.bits,
      steinerForestOriginalRankedDraws h root side node (fun point => (words (position (trial,root,tier,some (side,point)))).val.bits)⟩
  have gate : base = (position (trial,root,tier,none)).val := steinerForestTierSeedBase_eq G h trial root tier
  rw [gate,steinerForestIndexedSeedBits_at]
  congr 1
  unfold steinerForestOriginalRankedDraws
  apply List.ext_getElem?
  intro depth
  simp only [List.getElem?_map]
  by_cases sideFits : depth < node.val.length
  · let point := steinerHeightNodePrefix node (depth+1)
    let network := steinerForestNetworkIndex n h
    let key := (network.prodCongr network) (forestNetworkCopy.prodMap forestNetworkCopy (heightForestLegArc root side point))
    let rank := (heightNodeLexIndex (Equiv.refl (Fin n)) h point).val
    have found : ranked[depth]? = some ⟨key.1.val,key.2.val,rank⟩ :=
      steinerForestAncestorAddresses_getElem? root side node depth sideFits
    rw [found,List.getElem?_range sideFits]
    simp only [Option.map_some]
    have draw : steinerForestAncestorSeedAddress n h base side rank = (position (trial,root,tier,some (side,point))).val :=
      steinerForestAncestorSeedAddress_eq G h trial root tier side point
    change some (SteinerRankedHistoryDraw.mk key.1.val key.2.val
      (steinerForestIndexedSeedBits words (steinerForestAncestorSeedAddress n h base side rank))) =
      some ⟨key.1.val,key.2.val,(words (position (trial,root,tier,some (side,point)))).val.bits⟩
    rw [draw,steinerForestIndexedSeedBits_at]
  · have bound : node.val.length ≤ depth := Nat.le_of_not_gt sideFits
    have rankedBound : ranked.length ≤ depth := (steinerForestAncestorAddresses_length root side node).le.trans bound
    have rangeBound : (List.range node.val.length).length ≤ depth := by simpa only [List.length_range] using bound
    rw [List.getElem?_eq_none rankedBound,List.getElem?_eq_none rangeBound]
    rfl

end OnlineReachabilityPreservers
