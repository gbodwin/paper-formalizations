import OnlineReachabilityPreservers.SteinerBinaryForestLabelsWork

/-! Recover the metric-forest coordinates by arithmetic on its canonical vertex rank. -/

namespace OnlineReachabilityPreservers

private theorem forestRankDivide (small large base : ℕ) (inside : small < base) :
    (small+base*large)/base = large ∧ (small+base*large)%base = small := by
  have positive : 0 < base := Nat.zero_lt_of_lt inside
  constructor
  · rw [Nat.add_mul_div_left small large positive,Nat.div_eq_of_lt inside,Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt inside]

/-- The empty history has rank zero. A positive rank gives one label and a smaller history rank. -/
def steinerUnrankHeightHistory (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _+1, 0 => []
  | h+1, rank+1 =>
    let base := heightLexBlockCount n h
    rank/base :: steinerUnrankHeightHistory n h (rank%base)

/-- The arithmetic history decoder agrees with the canonical bounded history equivalence. -/
theorem steinerUnrankHeightHistory_rank {n h : ℕ} (history : HeightNode (Fin n) h) :
    steinerUnrankHeightHistory n h ((heightNodeLexIndex (Equiv.refl (Fin n)) h history).val) =
      history.val.map Fin.val := by
  induction h with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero history.property)
    simp only [steinerUnrankHeightHistory,empty,List.map_nil]
  | succ h ih =>
    obtain ⟨word,bound⟩ := history
    cases word with
    | nil => rfl
    | cons label rest =>
      let tail : HeightNode (Fin n) h := ⟨rest,Nat.le_of_succ_le_succ bound⟩
      let back := heightNodeLexIndex (Equiv.refl (Fin n)) h tail
      let base := heightLexBlockCount n h
      have rank := heightNodeLex_cons (Equiv.refl (Fin n)) label rest bound
      change (heightNodeLexIndex (Equiv.refl (Fin n)) (h+1) ⟨label::rest,bound⟩).val =
        label.val*base+back.val+1 at rank
      rw [rank,steinerUnrankHeightHistory]
      have digits := forestRankDivide back.val label.val base back.isLt
      have block : label.val*base+back.val = back.val+base*label.val := by ac_rfl
      change (label.val*base+back.val)/base :: steinerUnrankHeightHistory n h ((label.val*base+back.val)%base) =
        label.val::rest.map Fin.val
      rw [block,digits.1,digits.2,ih tail]

/-- The layer, root, orientation, and successive original labels of an indexed forest vertex. -/
structure SteinerForestRankFields where
  layer : ℕ
  root : ℕ
  outward : Bool
  history : List ℕ
  deriving DecidableEq, Repr

/-- Peel off the history block, the side bit, and the root and layer quotient. -/
def steinerForestRankFields (n h rank : ℕ) : SteinerForestRankFields :=
  let base := heightLexBlockCount n h
  let upper := rank/base
  let afterSide := upper/2
  ⟨afterSide/n,afterSide%n,upper%2 == 1,steinerUnrankHeightHistory n h (rank%base)⟩

/-- The index used by the metered and native weighted solvers decodes to the original vertex data. -/
theorem steinerForestRankFields_index {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) :
    let body := (ofLex vertex).2
    steinerForestRankFields n h (steinerForestNetworkIndex n h vertex).val =
      ⟨(ofLex vertex).1.val,(heightForestRoot body).val,heightForestSide body,
        (heightForestHistory body).val.map Fin.val⟩ := by
  let body := (ofLex vertex).2
  let base := heightLexBlockCount n h
  let side := heightForestSide body
  let sideNumber : ℕ := if side then 1 else 0
  let root := (heightForestRoot body).val
  let layer := (ofLex vertex).1.val
  let history := heightForestHistory body
  let low := heightNodeLexIndex (Equiv.refl (Fin n)) h history
  let rest := root+n*layer
  let upper := sideNumber+2*rest
  have rank : (steinerForestNetworkIndex n h vertex).val = low.val+base*upper := by
    rw [steinerForestNetworkIndex_value]
    change low.val+base*sideNumber+(2*base)*root+(n*(2*base))*layer = low.val+base*(sideNumber+2*(root+n*layer))
    ring
  obtain ⟨splitHistory,historyRank⟩ := forestRankDivide low.val upper base low.isLt
  have indicator (flag : Bool) : (if flag then (1 : ℕ) else 0) < 2 ∧ ((if flag then (1 : ℕ) else 0) == 1) = flag := by
    cases flag <;> decide
  have insideSide : sideNumber < 2 := (indicator side).1
  obtain ⟨splitSide,sideBit⟩ := forestRankDivide sideNumber rest 2 insideSide
  obtain ⟨splitRoot,rootRank⟩ := forestRankDivide root layer n (heightForestRoot body).isLt
  change steinerForestRankFields n h (steinerForestNetworkIndex n h vertex).val =
    ⟨layer,root,side,history.val.map Fin.val⟩
  rw [rank]
  change (⟨((low.val+base*upper)/base/2)/n,((low.val+base*upper)/base/2)%n,
    ((low.val+base*upper)/base)%2 == 1,steinerUnrankHeightHistory n h ((low.val+base*upper)%base)⟩ :
      SteinerForestRankFields) = _
  rw [splitHistory,historyRank]
  change upper/2 = rest at splitSide
  change upper%2 = sideNumber at sideBit
  rw [splitSide,sideBit]
  change rest/n = layer at splitRoot
  change rest%n = root at rootRank
  rw [splitRoot,rootRank,steinerUnrankHeightHistory_rank history]
  have bit : (sideNumber == 1) = side := (indicator side).2
  rw [bit]

/-- The arithmetic decoder returns the coordinates of the forest vertex at a supplied finite index. -/
theorem steinerForestRankFields_decode {n h : ℕ} (rank : Fin (steinerForestNetworkSize n h)) :
    let vertex := (steinerForestNetworkIndex n h).symm rank
    let body := (ofLex vertex).2
    steinerForestRankFields n h rank.val =
      ⟨(ofLex vertex).1.val,(heightForestRoot body).val,heightForestSide body,
        (heightForestHistory body).val.map Fin.val⟩ := by
  simpa only [Equiv.apply_symm_apply] using steinerForestRankFields_index ((steinerForestNetworkIndex n h).symm rank)

/-- The arithmetic fields of a valid index stay within the original root, layer, and history ranges. -/
theorem steinerForestRankFields_bounds {n h : ℕ} (rank : Fin (steinerForestNetworkSize n h)) :
    let fields := steinerForestRankFields n h rank.val
    fields.layer < 3 ∧ fields.root < n ∧ fields.history.length ≤ h ∧ ∀ label ∈ fields.history, label < n := by
  let vertex := (steinerForestNetworkIndex n h).symm rank
  have decoded := steinerForestRankFields_decode rank
  dsimp only at decoded ⊢
  rw [decoded]
  refine ⟨(ofLex vertex).1.isLt,(heightForestRoot (ofLex vertex).2).isLt,?_,?_⟩
  · rw [List.length_map]
    exact (heightForestHistory (ofLex vertex).2).property
  · intro label present
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    exact value.isLt

/-- The last history label gives the original vertex, with the root as the empty-history label. -/
def SteinerForestRankFields.originalLabel (fields : SteinerForestRankFields) : ℕ :=
  fields.history.getLastD fields.root

private theorem forestRankLastLabel {n h : ℕ} (root : Fin n) (history : HeightNode (Fin n) h) :
    (history.val.map Fin.val).getLastD root.val = (heightLabel root history).val := by
  rw [List.getLastD_map]
  have intact : (root::history.val).getLastD root = history.val.getLastD root := List.getLastD_cons
  rw [← intact,List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),Option.getD_some]
  rfl

/-- The terminal leaf predicate on the vertex body uses its decoded direction, full depth, and original label. -/
theorem steinerForestRankFields_leaf {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) (terminal : Fin n) (outward : Bool) :
    let body := (ofLex vertex).2
    let fields := steinerForestRankFields n h (steinerForestNetworkIndex n h vertex).val
    (if outward then sinkLeaf terminal body else sourceLeaf terminal body) ↔
      fields.outward = outward ∧ fields.history.length = h ∧ fields.originalLabel = terminal.val := by
  have decoded := steinerForestRankFields_index vertex
  dsimp only at decoded ⊢
  rw [decoded]
  simp only [SteinerForestRankFields.originalLabel,List.length_map,forestRankLastLabel]
  cases outward <;> simp [sourceLeaf,sinkLeaf,heightForestLabel,Fin.val_inj]

/-- The last decoded history label, or its root at depth zero, is the original graph label. -/
theorem steinerForestRankFields_originalLabel {n h : ℕ} (vertex : ForestNetworkVertex (Fin n) h) :
    (steinerForestRankFields n h (steinerForestNetworkIndex n h vertex).val).originalLabel =
      (heightForestLabel (ofLex vertex).2).val := by
  rw [steinerForestRankFields_index]
  exact forestRankLastLabel _ _

end OnlineReachabilityPreservers
