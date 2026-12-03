import OnlineReachabilityPreservers.HalfSixAdaptiveCutLowerBound

/-! The consecutive-cut lower bound at the original reference width. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

local notation "GadgetVertex" g => Option (Fin g × Fin 4)
abbrev PaddedTerminalVertex (g : ℕ) (W : Type*) := Sum (Option (Fin g × Fin 4)) W

def paddedTerminalRows {g q : ℕ} {W : Type*} (padding : Fin q → List W) :
    Fin (6*g+q) → List (PaddedTerminalVertex g W) :=
  Fin.addCases (fun i => (pairedTerminalRows i).map Sum.inl) (fun i => (padding i).map Sum.inr)

theorem paddedTerminalRows_left {g q : ℕ} {W : Type*} (padding : Fin q → List W) (i : Fin (6*g)) :
    paddedTerminalRows padding (Fin.castAdd q i) = (pairedTerminalRows i).map Sum.inl := by
  unfold paddedTerminalRows
  exact Fin.addCases_left i

theorem paddedTerminalRows_right {g q : ℕ} {W : Type*} (padding : Fin q → List W) (i : Fin q) :
    paddedTerminalRows padding (Fin.natAdd (6*g) i) = (padding i).map Sum.inr := by
  unfold paddedTerminalRows
  exact Fin.addCases_right i

theorem paddedTerminalRows_rank {g q : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W) (i : Fin (6*g)) (v : GadgetVertex g) :
    listVertexArrivalRank (paddedTerminalRows padding) (Fin.castAdd q i) (Sum.inl v) =
      listVertexArrivalRank pairedTerminalRows i v := by
  unfold listVertexArrivalRank
  let left : Fin (6*g) ↪ Fin (6*g+q) := ⟨Fin.castAdd q, Fin.castAdd_injective (6*g) q⟩
  let lhs := predecessors (occurrences (fun j => (paddedTerminalRows padding j).toFinset) (Sum.inl v))
    (Fin.castAdd q i)
  let rhs := (predecessors (occurrences (fun j => (pairedTerminalRows j).toFinset) v) i).map left
  have same : lhs = rhs := by
    ext j
    refine Fin.addCases (motive := fun j => j ∈ lhs ↔ j ∈ rhs) ?_ ?_ j
    · intro j
      change Fin.castAdd q j ∈ lhs ↔ left j ∈ rhs
      simp [lhs, rhs, predecessors, mem_occurrences, paddedTerminalRows_left]
      intro _
      rfl
    · intro j
      have tooLate : ¬Fin.natAdd (6*g) j < Fin.castAdd q i := by
        have bound := i.isLt
        change ¬6*g+j.val < i.val
        omega
      have outside : ∀ a : Fin (6*g), left a ≠ Fin.natAdd (6*g) j := by
        intro a eq
        have bound := a.isLt
        have values := congrArg Fin.val eq
        change a.val = 6*g+j.val at values
        omega
      simp [lhs, rhs, predecessors, tooLate, outside]
  change lhs.card = _
  rw [same, card_map]

def densePaddedTerminalWidth (g : ℕ) : ℕ := 4*(12*g+2*g*g)/(6*g+1)

theorem densePaddedTerminalWidth_range {g : ℕ} (large : 12 ≤ g) :
    g ≤ densePaddedTerminalWidth g ∧ densePaddedTerminalWidth g + 1 ≤ 2*g := by
  unfold densePaddedTerminalWidth
  have pos : 0 < 6*g+1 := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    nlinarith
  · apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have gap := Nat.mul_le_mul_left g (show 48 ≤ 4*g by omega)
    nlinarith


private theorem paddedTerminalRows_cut_restrict {g q D : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W)
    (cuts : PaddedTerminalVertex g W → Finset ℕ)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (paddedTerminalRows padding) cuts i).toFinset) w).card ≤ D)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths (paddedTerminalRows padding) cuts)) 6) :
    let own := cutListVertexPaths pairedTerminalRows (fun v => cuts (Sum.inl v))
    (∀ w, (occurrences (fun i => (own i).toFinset) w).card ≤ D) ∧
      HalfBridgeFree (BeforeIn own) 6 := by
  let ownCuts (v : GadgetVertex g) := cuts (Sum.inl v)
  let own := cutListVertexPaths pairedTerminalRows ownCuts
  let full := cutListVertexPaths (paddedTerminalRows padding) cuts
  let vMap (v : (GadgetVertex g) × ℕ) : PaddedTerminalVertex g W × ℕ := (Sum.inl v.1,v.2)
  let iMap : Fin (6*g) ↪ Fin (6*g+q) := ⟨Fin.castAdd q,Fin.castAdd_injective (6*g) q⟩
  have vInj : Function.Injective vMap := by
    intro x y eq
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst eq)) (congrArg (fun z : PaddedTerminalVertex g W × ℕ => z.2) eq)
  have rows (i : Fin (6*g)) : full (iMap i) = (own i).map vMap := by
    have cast : iMap i = Fin.castAdd q i := rfl
    dsimp only [full, own, cutListVertexPaths, rankedListVertexPaths]
    rw [cast, paddedTerminalRows_left, List.map_map, List.map_map]
    simp [Function.comp_def, paddedTerminalRows_rank, ownCuts, vMap]
  have simple (i : Fin (6*g)) : (own i).Nodup :=
    (pairedTerminalRows_simple i).map (fun _ _ eq => congrArg Prod.fst eq)
  have ownFree : HalfBridgeFree (BeforeIn own) 6 := by
    intro k fit b earlier
    let copy := b.mapVertices vMap vInj (fun i _ _ h => listBefore_map vMap ((simple i).map vInj) h)
    let longer : Bridge (BeforeIn full) k := copy.mapPaths iMap iMap.injective (fun i _ _ step => by
      simpa only [BeforeIn, rows i] using step)
    exact free fit longer (show (iMap (b.arc (Fin.last k))).val < (iMap b.river).val from earlier)
  have ownCap (w : (GadgetVertex g) × ℕ) :
      (occurrences (fun i => (own i).toFinset) w).card ≤ D := by
    let left := occurrences (fun i => (own i).toFinset) w
    let all := occurrences (fun i => (full i).toFinset) (vMap w)
    have subset : left.map iMap ⊆ all := by
      intro j on
      obtain ⟨i, hi, rfl⟩ := mem_map.mp on
      have present : w ∈ own i :=
        List.mem_toFinset.mp ((mem_occurrences (marks := fun i : Fin (6*g) => (own i).toFinset)).mp hi)
      apply (mem_occurrences (marks := fun i : Fin (6*g+q) => (full i).toFinset)).mpr
      apply List.mem_toFinset.mpr
      rw [rows i]
      exact List.mem_map_of_mem present
    have bound := (card_le_card subset).trans (capped (vMap w))
    rw [card_map] at bound
    exact bound
  exact ⟨ownCap,ownFree⟩

/-- Appending vertex-disjoint rows leaves the total cut lower bound on
the original gadget vertices intact. -/
theorem paddedTerminalRows_cut_lower_bound {g q D : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W) (wide : D + 1 ≤ 2*g)
    (cuts : PaddedTerminalVertex g W → Finset ℕ)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (paddedTerminalRows padding) cuts i).toFinset) w).card ≤ D)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths (paddedTerminalRows padding) cuts)) 6) :
    g ≤ ∑ v : GadgetVertex g, (cuts (Sum.inl v)).card := by
  obtain ⟨ownCap, ownFree⟩ := paddedTerminalRows_cut_restrict padding cuts capped free
  exact pairedTerminalRows_total_cut_lower_bound wide _ ownCap ownFree

/-- If the gadget corners stay uncut, all those required boundaries
lie at the shared terminal. -/
theorem paddedTerminalRows_terminal_cut_lower_bound {g q D : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W) (wide : D + 1 ≤ 2*g)
    (cuts : PaddedTerminalVertex g W → Finset ℕ)
    (uncut : ∀ j c, cuts (Sum.inl (some (j,c))) = ∅)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (paddedTerminalRows padding) cuts i).toFinset) w).card ≤ D)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths (paddedTerminalRows padding) cuts)) 6) :
    g ≤ (cuts (Sum.inl none)).card := by
  obtain ⟨ownCap, ownFree⟩ := paddedTerminalRows_cut_restrict padding cuts capped free
  exact pairedTerminalRows_actual_cut_lower_bound wide _ uncut ownCap ownFree

/-- A length-two path per ordered pair of a bipartite directed graph. -/
def denseTerminalPadding {g : ℕ} (i : Fin (g*g)) : List (Fin g ⊕ Fin g) :=
  let pair := finProdFinEquiv.symm i
  [Sum.inl pair.1, Sum.inr pair.2]

theorem densePaddedTerminalRows_length {g : ℕ} (i : Fin (6*g+g*g)) :
    (paddedTerminalRows (@denseTerminalPadding g) i).length = 2 := by
  refine Fin.addCases (motive := fun j => (paddedTerminalRows (@denseTerminalPadding g) j).length = 2) ?_ ?_ i
  · intro j
    rw [paddedTerminalRows_left, List.length_map, pairedTerminalRows_length]
  · intro j
    rw [paddedTerminalRows_right, List.length_map]
    rfl

theorem densePaddedTerminalRows_mass (g : ℕ) :
    (∑ i : Fin (6*g+g*g), (paddedTerminalRows (@denseTerminalPadding g) i).length) = 12*g+2*g*g := by
  simp only [densePaddedTerminalRows_length, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

theorem densePaddedTerminalRows_budget (g : ℕ) :
    Fintype.card (PaddedTerminalVertex g (Fin g ⊕ Fin g)) = 6*g+1 := by
  simp [PaddedTerminalVertex, Fintype.card_sum, Fintype.card_prod]
  omega

private theorem denseTerminalPadding_endpoints {g : ℕ} {i : Fin (g*g)} {x y : Fin g ⊕ Fin g}
    (step : BeforeIn denseTerminalPadding i x y) :
    x = Sum.inl (finProdFinEquiv.symm i).1 ∧ y = Sum.inr (finProdFinEquiv.symm i).2 :=
  listBefore_endpoints_of_pair rfl step

theorem denseTerminalPadding_fullFree (g k : ℕ) : BridgeFree (BeforeIn (@denseTerminalPadding g)) k := by
  intro d _
  refine ⟨?_⟩
  intro b
  have first := b.arcStep 0
  obtain ⟨start, mid⟩ := denseTerminalPadding_endpoints first
  cases d with
  | zero =>
    obtain ⟨start', finish'⟩ := denseTerminalPadding_endpoints b.riverStep
    have firstPart := Sum.inl.inj (start'.symm.trans start)
    have secondPart := Sum.inr.inj (finish'.symm.trans mid)
    exact b.river_ne_arc 0 (finProdFinEquiv.symm.injective (Prod.ext firstPart secondPart))
  | succ d =>
    let j : Fin (d+1+1) := ⟨1,by omega⟩
    have other := b.arcStep j
    have same : (0 : Fin (d+1+1)).succ = j.castSucc := rfl
    rw [← same,mid] at other
    obtain ⟨wrong,_⟩ := denseTerminalPadding_endpoints other
    cases wrong

/-- A bridge whose river is in an isolated component can be recovered there. -/
private theorem no_earlier_bridge_in_component
    {I J V W : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq V] [DecidableEq W]
    {rows : I → List V} {padded : J → List W} {cutoff d : ℕ}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (BeforeIn rows) cutoff)
    (row : I ↪ J) (vertex : V ↪ W)
    (ordered : ∀ i j, row i < row j → i < j)
    (realize : ∀ i, padded (row i) = (rows i).map vertex)
    (component : ∀ {i v}, v ∈ padded i → (v ∈ Set.range vertex ↔ i ∈ Set.range row))
    (fit : d+2 ≤ cutoff) (b : Bridge (BeforeIn padded) d) (riverOn : b.river ∈ Set.range row) :
    ¬ b.arc (Fin.last d) < b.river := by
  have vertexOn (i : Fin (d+2)) : b.vertex i ∈ Set.range vertex := by
    induction i using Fin.induction with
    | zero => exact (component b.riverStep.1).mpr riverOn
    | succ i prev =>
      exact (component (b.arcStep i).2.1).mpr ((component (b.arcStep i).1).mp prev)
  have arcOn (i : Fin (d+1)) : b.arc i ∈ Set.range row :=
    (component (b.arcStep i).1).mp (vertexOn i.castSucc)
  choose v vEq using vertexOn
  choose a aEq using arcOn
  obtain ⟨r,rEq⟩ := riverOn
  have steps {i x y} (step : BeforeIn padded (row i) (vertex x) (vertex y)) :
      BeforeIn rows i x y := by
    classical
    let nonempty : Nonempty V := ⟨x⟩
    let project := @Function.invFun _ _ nonempty vertex
    have recovers : Function.LeftInverse project vertex :=
      @Function.leftInverse_invFun V W nonempty vertex vertex.injective
    have same : ((padded (row i)).map project) = rows i := by
      rw [realize, List.map_map, recovers.comp_eq_id, List.map_id_fun, id_eq]
    simpa only [BeforeIn, same, recovers x, recovers y] using listBefore_map project (same.symm ▸ simple i) step
  let inner : Bridge (BeforeIn rows) d := {
    vertex := v
    arc := a
    river := r
    distinctVertices := fun i j eq => b.distinctVertices
      ((vEq i).symm.trans ((congrArg vertex eq).trans (vEq j)))
    distinctArcs := fun i j eq => b.distinctArcs
      ((aEq i).symm.trans ((congrArg row eq).trans (aEq j)))
    river_ne_arc := fun i eq => b.river_ne_arc i
      (rEq.symm.trans ((congrArg row eq).trans (aEq i)))
    riverStep := steps (by rw [rEq, vEq, vEq]; exact b.riverStep)
    arcStep := fun i => steps (by rw [aEq, vEq, vEq]; exact b.arcStep i) }
  intro early
  apply free fit inner
  change a (Fin.last d) < r
  apply ordered
  rwa [aEq, rEq]

private theorem paddedTerminalRows_groups {g q : ℕ} {W : Type*}
    {padding : Fin q → List W} {i : Fin (6*g+q)} {v : PaddedTerminalVertex g W}
    (on : v ∈ paddedTerminalRows padding i) :
    (∃ r x, Fin.castAdd q r = i ∧ Sum.inl x = v) ∨
    (∃ r x, Fin.natAdd (6*g) r = i ∧ Sum.inr x = v) := by
  let property (j : Fin (6*g+q)) := v ∈ paddedTerminalRows padding j →
    (∃ r x, Fin.castAdd q r = j ∧ Sum.inl x = v) ∨
    (∃ r x, Fin.natAdd (6*g) r = j ∧ Sum.inr x = v)
  suffices ∀ j, property j from this i on
  intro j
  refine Fin.addCases (motive := property) ?_ ?_ j
  · intro r on
    rw [paddedTerminalRows_left] at on
    obtain ⟨x,_,eq⟩ := List.mem_map.mp on
    exact Or.inl ⟨r,x,rfl,eq⟩
  · intro r on
    rw [paddedTerminalRows_right] at on
    obtain ⟨x,_,eq⟩ := List.mem_map.mp on
    exact Or.inr ⟨r,x,rfl,eq⟩

theorem paddedTerminalRows_halfFree {g q k : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W) (simple : ∀ i, (padding i).Nodup)
    (free : HalfBridgeFree (BeforeIn padding) k) :
    HalfBridgeFree (BeforeIn (paddedTerminalRows (g := g) padding)) k := by
  let rowLeft : Fin (6*g) ↪ Fin (6*g+q) := ⟨Fin.castAdd q,Fin.castAdd_injective (6*g) q⟩
  let rowRight : Fin q ↪ Fin (6*g+q) := ⟨Fin.natAdd (6*g),Fin.natAdd_injective q (6*g)⟩
  let vertexLeft : (GadgetVertex g) ↪ PaddedTerminalVertex g W := ⟨Sum.inl,Sum.inl_injective⟩
  let vertexRight : W ↪ PaddedTerminalVertex g W := ⟨Sum.inr,Sum.inr_injective⟩
  have apart {x : Fin (6*g)} {y : Fin q} : rowLeft x ≠ rowRight y := by
    intro same
    have diff := congrArg Fin.val same
    change x.val = 6*g+y.val at diff
    have small := x.isLt
    omega
  have componentLeft {i v} (on : v ∈ paddedTerminalRows padding i) :
      (v ∈ Set.range vertexLeft ↔ i ∈ Set.range rowLeft) := by
    rcases paddedTerminalRows_groups on with ⟨r,x,rEq,vEq⟩ | ⟨r,x,rEq,vEq⟩
    · exact ⟨fun _ => ⟨r,rEq⟩,fun _ => ⟨x,vEq⟩⟩
    · constructor
      · rintro ⟨y,eq⟩
        have impossible := eq.trans vEq.symm
        cases impossible
      · rintro ⟨j,eq⟩
        exact (apart (eq.trans rEq.symm)).elim
  have componentRight {i v} (on : v ∈ paddedTerminalRows padding i) :
      (v ∈ Set.range vertexRight ↔ i ∈ Set.range rowRight) := by
    rcases paddedTerminalRows_groups on with ⟨r,x,rEq,vEq⟩ | ⟨r,x,rEq,vEq⟩
    · constructor
      · rintro ⟨y,eq⟩
        have impossible := eq.trans vEq.symm
        cases impossible
      · rintro ⟨j,eq⟩
        exact (apart (rEq.trans eq.symm)).elim
    · exact ⟨fun _ => ⟨r,rEq⟩,fun _ => ⟨x,vEq⟩⟩
  intro d fit b
  rcases paddedTerminalRows_groups b.riverStep.1 with ⟨r,x,rEq,vEq⟩ | ⟨r,x,rEq,vEq⟩
  · exact no_earlier_bridge_in_component pairedTerminalRows_simple (pairedTerminalRows_halfFree g k)
      rowLeft vertexLeft (fun _ _ h => h) (paddedTerminalRows_left padding)
      (fun {_ _} => componentLeft) fit b ⟨r,rEq⟩
  · exact no_earlier_bridge_in_component simple free rowRight vertexRight
      (fun _ _ h => Nat.add_lt_add_iff_left.mp h) (paddedTerminalRows_right padding)
      (fun {_ _} => componentRight) fit b ⟨r,rEq⟩


theorem paddedTerminalRows_simple {g q : ℕ} {W : Type*}
    (padding : Fin q → List W) (simple : ∀ i, (padding i).Nodup) (i : Fin (6*g+q)) :
    (paddedTerminalRows padding i).Nodup := by
  refine Fin.addCases (motive := fun i => (paddedTerminalRows padding i).Nodup) ?_ ?_ i
  · intro j
    rw [paddedTerminalRows_left]
    exact (pairedTerminalRows_simple j).map Sum.inl_injective
  · intro j
    rw [paddedTerminalRows_right]
    exact (simple j).map Sum.inr_injective

private theorem unique_intersection_map {T X : Type*} {x y : X} {a b : List T} {embed : T → X}
    (injective : Function.Injective embed)
    (oldUnique : ∀ {u v}, u ∈ a → u ∈ b → v ∈ a → v ∈ b → u = v)
    (xa : x ∈ a.map embed) (xb : x ∈ b.map embed)
    (ya : y ∈ a.map embed) (yb : y ∈ b.map embed) : x = y := by
  obtain ⟨u, ua, xEq⟩ := List.mem_map.mp xa
  obtain ⟨u', ub, xEq'⟩ := List.mem_map.mp xb
  obtain ⟨v, va, yEq⟩ := List.mem_map.mp ya
  obtain ⟨v', vb, yEq'⟩ := List.mem_map.mp yb
  have sameU := injective (xEq.trans xEq'.symm)
  have sameV := injective (yEq.trans yEq'.symm)
  exact xEq.symm.trans ((congrArg embed (oldUnique ua (sameU.symm ▸ ub)
    va (sameV.symm ▸ vb))).trans yEq)

theorem paddedTerminalRows_unique {g q : ℕ} {W : Type*} {padding : Fin q → List W}
    (unique : ∀ {i j x y}, i ≠ j → x ∈ padding i → x ∈ padding j → y ∈ padding i → y ∈ padding j → x = y)
    {i j : Fin (6*g+q)} {x y : PaddedTerminalVertex g W} (apart : i ≠ j)
    (xi : x ∈ paddedTerminalRows padding i) (xj : x ∈ paddedTerminalRows padding j)
    (yi : y ∈ paddedTerminalRows padding i) (yj : y ∈ paddedTerminalRows padding j) : x = y := by
  rcases paddedTerminalRows_groups xi with ⟨a,u,rfl,hx⟩ | ⟨a,u,rfl,hx⟩ <;>
    rcases paddedTerminalRows_groups xj with ⟨b,v,rfl,hx'⟩ | ⟨b,v,rfl,hx'⟩
  · rw [paddedTerminalRows_left] at xi xj yi yj
    exact unique_intersection_map Sum.inl_injective
      (pairedTerminalRows_unique (fun eq => apart (congrArg (Fin.castAdd q) eq))) xi xj yi yj
  · have impossible := hx.trans hx'.symm
    cases impossible
  · have impossible := hx.trans hx'.symm
    cases impossible
  · rw [paddedTerminalRows_right] at xi xj yi yj
    exact unique_intersection_map Sum.inr_injective
      (unique (fun eq => apart (congrArg (Fin.natAdd (6*g)) eq))) xi xj yi yj

private theorem denseTerminalPadding_unique {g : ℕ} {i j : Fin (g*g)} {x y : Fin g ⊕ Fin g}
    (apart : i ≠ j) (xi : x ∈ denseTerminalPadding i) (xj : x ∈ denseTerminalPadding j)
    (yi : y ∈ denseTerminalPadding i) (yj : y ∈ denseTerminalPadding j) : x = y := by
  cases x <;> cases y <;> simp [denseTerminalPadding] at xi xj yi yj
  · rw [xi,yi]
  · exact (apart (finProdFinEquiv.symm.injective (Prod.ext (xi.symm.trans xj) (yi.symm.trans yj)))).elim
  · exact (apart (finProdFinEquiv.symm.injective (Prod.ext (yi.symm.trans yj) (xi.symm.trans xj)))).elim
  · rw [xi,yi]

theorem densePaddedTerminalRows_simple {g : ℕ} (i : Fin (6*g+g*g)) :
    (paddedTerminalRows (@denseTerminalPadding g) i).Nodup :=
  paddedTerminalRows_simple _ (fun _ => by simp [denseTerminalPadding]) i

theorem densePaddedTerminalRows_unique {g : ℕ} {i j : Fin (6*g+g*g)}
    {x y : PaddedTerminalVertex g (Fin g ⊕ Fin g)} (apart : i ≠ j)
    (xi : x ∈ paddedTerminalRows denseTerminalPadding i) (xj : x ∈ paddedTerminalRows denseTerminalPadding j)
    (yi : y ∈ paddedTerminalRows denseTerminalPadding i) (yj : y ∈ paddedTerminalRows denseTerminalPadding j) :
    x = y :=
  paddedTerminalRows_unique (fun {_ _ _ _} => denseTerminalPadding_unique) apart xi xj yi yj

theorem densePaddedTerminalRows_halfFree (g k : ℕ) :
    HalfBridgeFree (BeforeIn (paddedTerminalRows (g := g) (@denseTerminalPadding g))) k :=
  paddedTerminalRows_halfFree _ (fun _ => by simp [denseTerminalPadding])
    (denseTerminalPadding_fullFree g k).halfFree

theorem densePaddedTerminalRows_reference_width (g : ℕ) :
    4*(∑ i : Fin (6*g+g*g), (paddedTerminalRows (@denseTerminalPadding g) i).length) /
      Fintype.card (PaddedTerminalVertex g (Fin g ⊕ Fin g)) = densePaddedTerminalWidth g := by
  rw [densePaddedTerminalRows_mass, densePaddedTerminalRows_budget]
  rfl

/-- At the reference width, completing a full-incidence consecutive
split still needs at least `g` cuts on the gadget vertices. -/
theorem densePaddedTerminalRows_cut_lower_bound {g : ℕ} (large : 12 ≤ g)
    (cuts : PaddedTerminalVertex g (Fin g ⊕ Fin g) → Finset ℕ)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (paddedTerminalRows denseTerminalPadding)
      cuts i).toFinset) w).card ≤ densePaddedTerminalWidth g)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths (paddedTerminalRows denseTerminalPadding) cuts)) 6) :
    g ≤ ∑ v : GadgetVertex g, (cuts (Sum.inl v)).card :=
  paddedTerminalRows_cut_lower_bound _ (densePaddedTerminalWidth_range large).2 cuts capped free

/-- With the gadget corners fixed, all required cuts at the reference
width are shared-terminal cuts. -/
theorem densePaddedTerminalRows_terminal_cut_lower_bound {g : ℕ} (large : 12 ≤ g)
    (cuts : PaddedTerminalVertex g (Fin g ⊕ Fin g) → Finset ℕ)
    (uncut : ∀ j c, cuts (Sum.inl (some (j,c))) = ∅)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (paddedTerminalRows denseTerminalPadding)
      cuts i).toFinset) w).card ≤ densePaddedTerminalWidth g)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths (paddedTerminalRows denseTerminalPadding) cuts)) 6) :
    g ≤ (cuts (Sum.inl none)).card :=
  paddedTerminalRows_terminal_cut_lower_bound _ (densePaddedTerminalWidth_range large).2 cuts uncut capped free


theorem paddedTerminalRows_degree {g q : ℕ} {W : Type*} [DecidableEq W]
    (padding : Fin q → List W) (v : GadgetVertex g) :
    (occurrences (fun i => (paddedTerminalRows padding i).toFinset) (Sum.inl v)).card =
      (occurrences (fun i => (pairedTerminalRows i).toFinset) v).card := by
  let embed : Fin (6*g) ↪ Fin (6*g+q) := ⟨Fin.castAdd q, Fin.castAdd_injective (6*g) q⟩
  let lhs := occurrences (fun i => (paddedTerminalRows padding i).toFinset) (Sum.inl v)
  let base := occurrences (fun i => (pairedTerminalRows i).toFinset) v
  have same : lhs = base.map embed := by
    ext i
    refine Fin.addCases (motive := fun j => j ∈ lhs ↔ j ∈ base.map embed) ?_ ?_ i
    · intro j
      change embed j ∈ lhs ↔ embed j ∈ base.map embed
      simp [lhs, base, mem_occurrences, embed, paddedTerminalRows_left]
    · intro j
      have separate : ∀ h : Fin (6*g), embed h ≠ Fin.natAdd (6*g) j := by
        intro h eq
        have values := congrArg Fin.val eq
        change h.val = 6*g+j.val at values
        have upper := h.isLt
        omega
      simp [lhs, base, mem_occurrences, paddedTerminalRows_right, separate]
  change lhs.card = base.card
  rw [same, card_map]

theorem densePaddedTerminalRows_terminal_degree (g : ℕ) :
    (occurrences (fun i => (paddedTerminalRows (g := g) (@denseTerminalPadding g) i).toFinset)
      (Sum.inl none)).card = 4*g := by
  rw [paddedTerminalRows_degree, pairedTerminal_degree]

theorem densePaddedTerminalRows_terminal_degree_ratio {g : ℕ} (large : 12 ≤ g) :
    (occurrences (fun i => (paddedTerminalRows (g := g) (@denseTerminalPadding g) i).toFinset)
      (Sum.inl none)).card / densePaddedTerminalWidth g ≤ 4 := by
  have lower := (densePaddedTerminalWidth_range large).1
  have pos : 0 < densePaddedTerminalWidth g := by omega
  rw [densePaddedTerminalRows_terminal_degree]
  calc
    _ ≤ 4*densePaddedTerminalWidth g / densePaddedTerminalWidth g :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 4 lower)
    _ = 4 := Nat.mul_div_cancel _ pos


theorem denseTerminalPadding_degree {g : ℕ} (v : Fin g ⊕ Fin g) :
    (occurrences (fun i => (denseTerminalPadding i).toFinset) v).card = g := by
  let code : Fin g × Fin g ≃ Fin (g*g) := finProdFinEquiv
  cases v with
  | inl x =>
    let embed : Fin g ↪ Fin (g*g) :=
      ⟨fun y => code (x,y), fun _ _ equal => congrArg Prod.snd (code.injective equal)⟩
    have eq : occurrences (fun i => (denseTerminalPadding i).toFinset) (Sum.inl x) = univ.map embed := by
      ext i
      simp only [mem_occurrences, List.mem_toFinset, mem_map, mem_univ, true_and]
      constructor
      · intro on
        change Sum.inl x ∈ [Sum.inl (code.symm i).1, Sum.inr (code.symm i).2] at on
        have eq : x = (code.symm i).1 := by simpa using on
        refine ⟨(code.symm i).2, ?_⟩
        change code (x, (code.symm i).2) = i
        rw [eq]
        exact code.apply_symm_apply i
      · rintro ⟨y,rfl⟩
        change Sum.inl x ∈ [Sum.inl (code.symm (code (x,y))).1, Sum.inr (code.symm (code (x,y))).2]
        simp
    rw [eq, card_map, card_univ, Fintype.card_fin]
  | inr y =>
    let embed : Fin g ↪ Fin (g*g) :=
      ⟨fun x => code (x,y), fun _ _ equal => congrArg Prod.fst (code.injective equal)⟩
    have eq : occurrences (fun i => (denseTerminalPadding i).toFinset) (Sum.inr y) = univ.map embed := by
      ext i
      simp only [mem_occurrences, List.mem_toFinset, mem_map, mem_univ, true_and]
      constructor
      · intro on
        change Sum.inr y ∈ [Sum.inl (code.symm i).1, Sum.inr (code.symm i).2] at on
        have eq : y = (code.symm i).2 := by simpa using on
        refine ⟨(code.symm i).1, ?_⟩
        change code ((code.symm i).1,y) = i
        rw [eq]
        exact code.apply_symm_apply i
      · rintro ⟨x,rfl⟩
        change Sum.inr y ∈ [Sum.inl (code.symm (code (x,y))).1, Sum.inr (code.symm (code (x,y))).2]
        simp
    rw [eq, card_map, card_univ, Fintype.card_fin]

/-- Keeping just the bipartite rows meets all four original caps and
keeps at least two thirds of the mass of the padded family. -/
theorem denseTerminalPadding_cleaner {g : ℕ} (large : 12 ≤ g) :
    Function.Injective (@denseTerminalPadding g) ∧
    (∀ i : Fin (g*g), (denseTerminalPadding i).length = 2 ∧ (denseTerminalPadding i).Nodup) ∧
    Fintype.card (Fin g ⊕ Fin g) ≤ 6*g+1 ∧ g*g ≤ 6*g+g*g ∧
    (2*(12*g+2*g*g) ≤ 3*(∑ i : Fin (g*g), (denseTerminalPadding i).length)) ∧
    frozenListCaps (6*g+1) (6*g+g*g) (12*g+2*g*g) (@denseTerminalPadding g) := by
  have length (i : Fin (g*g)) : (denseTerminalPadding i).length = 2 := rfl
  have total : (∑ i : Fin (g*g), (denseTerminalPadding i).length) = 2*g*g := by
    simp only [length, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ring
  have largeReal : (12 : ℝ) ≤ g := by exact_mod_cast large
  have growth : 12*g ≤ g*g := by
    have times := Nat.mul_le_mul_right g large
    exact times
  refine ⟨?_,fun i => ⟨length i,by simp [denseTerminalPadding]⟩,?_,by omega,?_,?_⟩
  · intro i j equal
    have starts := congrArg List.head? equal
    have ends := congrArg List.getLast? equal
    simp [denseTerminalPadding] at starts ends
    exact finProdFinEquiv.symm.injective (Prod.ext starts ends)
  · simp [Fintype.card_sum]
    omega
  · rw [total]
    nlinarith only [growth]
  have gn : (0 : ℝ) < 6*g+1 := by positivity
  have gp : (0 : ℝ) < 6*g+g*g := by positivity
  constructor
  · intro v
    rw [denseTerminalPadding_degree]
    push_cast
    constructor
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*(6*g+1))).mpr
      nlinarith
    · apply (le_div_iff₀ gn).mpr
      nlinarith
  · intro i
    rw [length]
    push_cast
    constructor
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*(6*g+g*g))).mpr
      nlinarith
    · apply (le_div_iff₀ gp).mpr
      nlinarith

end OnlineReachabilityPreservers.SourceAudit
