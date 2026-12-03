import OnlineReachabilityPreservers.HalfFiveBranchingCleaning
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth
import OnlineReachabilityPreservers.ShortGraphWalkBridgeExclusion

/-! Audit the joint scope of the few-link and sparse-branching cleaning
conditions using fixed color sequences in a high-girth bipartite graph. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

private abbrev AuditGroup := ReducedWordGroup 12 60
private abbrev AuditVertex := AuditGroup ⊕ AuditGroup
private abbrev auditGraph : SimpleGraph AuditVertex :=
  pathIncidenceGraph (reducedWordSupport (size := 12) (limit := 60))

private def auditColorMove (c : Fin 12) : AuditVertex ≃ AuditVertex :=
  (Equiv.sumCongr (Equiv.mulLeft (reducedWordPermutation c))
    (Equiv.mulLeft (reducedWordPermutation c))).trans (Equiv.sumComm _ _)

private theorem auditColorMove_involutive (c : Fin 12) : Function.Involutive (auditColorMove c) := by
  intro x
  cases x <;> simp [auditColorMove, ← mul_assoc, reducedWordPermutation_square]

private theorem auditColorMove_adj (c : Fin 12) (x : AuditVertex) :
    auditGraph.Adj x (auditColorMove c x) := by
  cases x with
  | inl g => exact List.mem_ofFn.mpr ⟨c, rfl⟩
  | inr g =>
    apply List.mem_ofFn.mpr
    refine ⟨c, ?_⟩
    change reducedWordPermutation c * (reducedWordPermutation c * g) = g
    rw [← mul_assoc, reducedWordPermutation_square, one_mul]

private theorem auditColorMove_color_injective (x : AuditVertex) :
    Function.Injective (fun c => auditColorMove c x) := by
  intro a b equal
  cases x with
  | inl g =>
    have e := Sum.inr.inj equal
    exact reducedWordPermutation_injective (by decide) (mul_right_cancel e)
  | inr g =>
    have e := Sum.inl.inj equal
    exact reducedWordPermutation_injective (by decide) (mul_right_cancel e)

private def auditPrefixGroup (t : ℕ) : AuditGroup :=
  (((List.finRange 12).take t).reverse.map reducedWordPermutation).prod

private theorem auditPrefixGroup_succ (t : ℕ) (inside : t < 12) :
    auditPrefixGroup (t + 1) = reducedWordPermutation ⟨t,inside⟩ * auditPrefixGroup t := by
  have bound : t < (List.finRange 12).length := by simpa using inside
  simp [auditPrefixGroup, List.take_succ_eq_append_getElem bound]

private def auditPrefix (t : ℕ) : AuditVertex ≃ AuditVertex :=
  let base := Equiv.sumCongr (Equiv.mulLeft (auditPrefixGroup t)) (Equiv.mulLeft (auditPrefixGroup t))
  if t % 2 = 0 then base else base.trans (Equiv.sumComm _ _)

private theorem auditPrefix_succ (x : AuditVertex) (t : ℕ) (inside : t < 12) :
    auditPrefix (t + 1) x = auditColorMove ⟨t,inside⟩ (auditPrefix t x) := by
  have toggle : (t + 1) % 2 = 0 ↔ t % 2 ≠ 0 := by omega
  by_cases even : t % 2 = 0 <;> cases x <;>
    simp [auditPrefix,auditColorMove,toggle,even,auditPrefixGroup_succ t inside,mul_assoc]

private theorem auditPrefix_time_injective (x : AuditVertex) :
    Function.Injective (fun t : Fin 13 => auditPrefix t.val x) := by
  have distinct {a b : Fin 13} (lt : a < b) :
      auditPrefix a.val x ≠ auditPrefix b.val x := by
    intro equal
    let colors := List.finRange 12
    let initial := colors.take a.val
    let middle := (colors.take b.val).drop a.val
    have parts : colors.take b.val = initial ++ middle := by
      have p : (colors.take b.val).take a.val = initial := by
        simp only [initial, List.take_take, min_eq_left (show a.val ≤ b.val from lt.le)]
      calc
        _ = (colors.take b.val).take a.val ++ middle := (List.take_append_drop _ _).symm
        _ = _ := by rw [p]
    have notEmpty : middle.reverse ≠ [] := by
      intro empty
      have len := congrArg List.length empty
      have aMax := a.isLt
      have bMax := b.isLt
      simp [middle, colors, List.length_take, min_eq_left (show b.val ≤ 12 by omega)] at len
      omega
    have small : middle.reverse.length ≤ 60 := by
      simp [middle, colors, List.length_take]
      omega
    have noRepeat : middle.reverse.Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange 12).take.drop)
    have chain : middle.reverse.IsChain (· ≠ ·) := noRepeat.isChain
    have split : auditPrefixGroup b.val =
        (middle.reverse.map reducedWordPermutation).prod * auditPrefixGroup a.val := by
      change ((colors.take b.val).reverse.map reducedWordPermutation).prod = _
      rw [parts, List.reverse_append, List.map_append, List.prod_append]
      rfl
    have projection : auditPrefixGroup a.val * Sum.elim id id x =
        auditPrefixGroup b.val * Sum.elim id id x := by
      have p := congrArg (Sum.elim id id) equal
      cases x <;> by_cases ea : a.val % 2 = 0 <;> by_cases eb : b.val % 2 = 0 <;>
        simpa [auditPrefix, ea, eb] using p
    have identity : (middle.reverse.map (@reducedWordPermutation 12 60)).prod = 1 := by
      have eq := mul_right_cancel projection
      rw [split] at eq
      exact mul_right_cancel (eq.symm.trans (one_mul _).symm)
    exact reducedWordPermutation_prod_ne_one _ notEmpty small chain identity
  intro a b same
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (distinct lt same).elim
  · exact eq
  · exact (distinct gt same.symm).elim

noncomputable section

local instance : Fintype AuditGroup := Fintype.ofFinite _

private abbrev auditGroupCount := Fintype.card AuditGroup
private abbrev auditSize := auditGroupCount + auditGroupCount

private noncomputable def auditLabel : AuditVertex ≃ Fin auditSize :=
  (Equiv.sumCongr (Fintype.equivFin AuditGroup) (Fintype.equivFin AuditGroup)).trans finSumFinEquiv

private theorem auditLabel_left_lt_right (g h : AuditGroup) :
    auditLabel (.inl g) < auditLabel (.inr h) := by
  change (finSumFinEquiv (Sum.inl (Fintype.equivFin AuditGroup g))).val <
    (finSumFinEquiv (Sum.inr (Fintype.equivFin AuditGroup h))).val
  rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have bound := (Fintype.equivFin AuditGroup g).isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  omega

private noncomputable def auditPosition (i : Fin auditSize) (t : ℕ) : Fin auditSize :=
  auditLabel (auditPrefix t (auditLabel.symm i))

private theorem auditPosition_injective (t : ℕ) :
    Function.Injective (fun i => auditPosition i t) :=
  auditLabel.injective.comp ((auditPrefix t).injective.comp auditLabel.symm.injective)

private noncomputable def indexedAuditRows (i : Fin auditSize) : List (Fin auditSize) :=
  List.ofFn (fun t : Fin 13 => auditPosition i t.val)

private theorem indexedAuditRows_length (i : Fin auditSize) : (indexedAuditRows i).length = 13 := by
  simp [indexedAuditRows]

private theorem indexedAuditRows_nodup (i : Fin auditSize) : (indexedAuditRows i).Nodup := by
  apply List.nodup_ofFn.mpr
  have inject := auditPrefix_time_injective (auditLabel.symm i)
  exact fun _ _ same => inject (auditLabel.injective same)

private noncomputable def indexedAuditGraph : SimpleGraph (Fin auditSize) :=
  auditGraph.comap auditLabel.symm

private theorem indexedAuditGraph_girth : (60 : ℕ∞) < indexedAuditGraph.egirth := by
  let iso : indexedAuditGraph ≃g auditGraph := SimpleGraph.Iso.comap auditLabel.symm auditGraph
  exact (reducedWordSupport_egirth 12 60).trans_le (SimpleGraph.IsContained.egirth_le ⟨iso.toCopy⟩)

private theorem indexedAuditRows_chain (i : Fin auditSize) :
    (indexedAuditRows i).IsChain indexedAuditGraph.Adj := by
  apply List.isChain_ofFn.mpr
  intro t bound
  change auditGraph.Adj (auditLabel.symm (auditPosition i t))
    (auditLabel.symm (auditPosition i (t + 1)))
  simp only [auditPosition, Equiv.symm_apply_apply]
  rw [auditPrefix_succ _ t (by omega)]
  exact auditColorMove_adj _ _

private theorem indexedAuditRows_nonempty (i : Fin auditSize) : indexedAuditRows i ≠ [] := by
  simp [indexedAuditRows]

private noncomputable def indexedAuditPath (i : Fin auditSize) :
    indexedAuditGraph.Walk ((indexedAuditRows i).head (indexedAuditRows_nonempty i))
      ((indexedAuditRows i).getLast (indexedAuditRows_nonempty i)) :=
  Walk.ofSupport (indexedAuditRows i) (indexedAuditRows_nonempty i) (indexedAuditRows_chain i)

private theorem indexedAuditPath_support (i : Fin auditSize) :
    (indexedAuditPath i).support = indexedAuditRows i :=
  Walk.support_ofSupport _ _

private theorem indexedAuditPath_length (i : Fin auditSize) : (indexedAuditPath i).length = 12 := by
  simp [indexedAuditPath, indexedAuditRows_length]

private theorem indexedAuditPath_simple (i : Fin auditSize) : (indexedAuditPath i).IsPath := by
  rw [Walk.isPath_def, indexedAuditPath_support]
  exact indexedAuditRows_nodup i

private theorem indexedAuditPath_getVert (i : Fin auditSize) {t : ℕ} (within : t < 13) :
    (indexedAuditPath i).getVert t = auditPosition i t := by
  calc
    _ = (indexedAuditPath i).support[t]'(by rw [indexedAuditPath_support, indexedAuditRows_length]; exact within) :=
      (indexedAuditPath i).getVert_eq_support_getElem (by rw [indexedAuditPath_length]; omega)
    _ = (indexedAuditRows i)[t]'(by rw [indexedAuditRows_length]; exact within) :=
      getElem_congr (indexedAuditPath_support i) rfl
        (by rw [indexedAuditPath_support, indexedAuditRows_length]; exact within)
    _ = _ := List.getElem_ofFn _

private theorem indexedAuditDart_step {i : Fin auditSize} {d : indexedAuditGraph.Dart}
    (on : d ∈ (indexedAuditPath i).darts) :
    ∃ t : Fin 12, d.fst = auditPosition i t.val ∧ d.snd = auditPosition i (t.val + 1) := by
  obtain ⟨t, inside, eq⟩ := List.mem_iff_getElem.mp on
  have tSmall : t < 12 := by simpa only [Walk.length_darts, indexedAuditPath_length] using inside
  rw [Walk.darts_getElem_eq_getVert] at eq
  refine ⟨⟨t,tSmall⟩, ?_, ?_⟩
  · rw [← eq]
    exact indexedAuditPath_getVert i (by omega)
  · rw [← eq]
    exact indexedAuditPath_getVert i (by omega)

private theorem indexedAuditDart_unique {i j : Fin auditSize} {d : indexedAuditGraph.Dart}
    (onI : d ∈ (indexedAuditPath i).darts) (onJ : d ∈ (indexedAuditPath j).darts) : i = j := by
  obtain ⟨t, fromI, toI⟩ := indexedAuditDart_step onI
  obtain ⟨u, fromJ, toJ⟩ := indexedAuditDart_step onJ
  have origins := fromI.symm.trans fromJ
  have destinations := toI.symm.trans toJ
  have sameStart := auditLabel.injective origins
  have sameEnd := auditLabel.injective destinations
  rw [auditPrefix_succ _ _ t.isLt, auditPrefix_succ _ _ u.isLt, ← sameStart] at sameEnd
  have same : t = u := auditColorMove_color_injective _ sameEnd
  exact auditPosition_injective t.val (same ▸ origins)

private theorem indexedAuditRows_full_five : BridgeFree (Before indexedAuditRows) 5 := by
  apply bridgeFree_of_short_owned_graph_paths (L := 12)
    (fun i d => d ∈ (indexedAuditPath i).darts)
    (fun {_ _ _} h k => indexedAuditDart_unique h k)
  · intro i x y forward
    have step : Before (fun _ : Unit => (indexedAuditPath i).support) () x y := by
      simpa only [SourceAudit.BeforeIn,indexedAuditPath_support] using forward
    obtain ⟨leg, sub⟩ := exists_graph_walk_segment_of_before (indexedAuditPath i) step
    exact ⟨leg, Walk.isPath_of_isSubwalk sub (indexedAuditPath_simple i),
      (Walk.length_le_of_isSubwalk sub).trans_eq (indexedAuditPath_length i), sub.darts_subset⟩
  · exact indexedAuditGraph_girth


private theorem auditPosition_time_injective (i : Fin auditSize) :
    Function.Injective (fun t : Fin 13 => auditPosition i t.val) :=
  List.nodup_ofFn.mp (indexedAuditRows_nodup i)

private theorem auditPosition_on (i : Fin auditSize) (t : Fin 13) :
    auditPosition i t.val ∈ indexedAuditRows i :=
  List.mem_ofFn.mpr ⟨t, rfl⟩

private theorem auditPosition_idxOf (i : Fin auditSize) (t : Fin 13) :
    (indexedAuditRows i).idxOf (auditPosition i t.val) = t.val := by
  have inside : t.val < (indexedAuditRows i).length := by
    rw [indexedAuditRows_length]
    exact t.isLt
  simpa only [indexedAuditRows, List.getElem_ofFn] using
    (indexedAuditRows_nodup i).idxOf_getElem t.val inside

private theorem auditPosition_before (i : Fin auditSize) {a b : Fin 13} (earlier : a < b) :
    Before indexedAuditRows i (auditPosition i a.val) (auditPosition i b.val) :=
  ⟨auditPosition_on i a, auditPosition_on i b, by rwa [auditPosition_idxOf, auditPosition_idxOf]⟩

private noncomputable def auditMate (i : Fin auditSize) (t : Fin 12) : Fin auditSize :=
  auditLabel ((auditPrefix t.val).symm (auditColorMove t (auditPrefix t.val (auditLabel.symm i))))

private theorem auditMate_start (i : Fin auditSize) (t : Fin 12) :
    auditPosition (auditMate i t) t.val = auditPosition i (t.val + 1) := by
  simp only [auditPosition,auditMate,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rw [auditPrefix_succ _ _ t.isLt]

private theorem auditMate_finish (i : Fin auditSize) (t : Fin 12) :
    auditPosition (auditMate i t) (t.val + 1) = auditPosition i t.val := by
  simp only [auditPosition,auditMate,Equiv.symm_apply_apply]
  rw [auditPrefix_succ _ _ t.isLt, Equiv.apply_symm_apply, auditColorMove_involutive]

private theorem auditMate_right_of_left (g : AuditGroup) (t : Fin 12) :
    ∃ h, auditMate (auditLabel (.inl g)) t = auditLabel (.inr h) := by
  let start := (auditPrefix t.val).symm (auditColorMove t (auditPrefix t.val (.inl g)))
  have endpoint : auditPrefix t.val start = auditColorMove t (auditPrefix t.val (.inl g)) :=
    Equiv.apply_symm_apply _ _
  have raw : auditMate (auditLabel (.inl g)) t = auditLabel start := by
    simp only [auditMate, Equiv.symm_apply_apply, start]
  cases branch : start with
  | inl h =>
    rw [branch] at endpoint
    by_cases even : t.val % 2 = 0 <;> simp [auditPrefix, auditColorMove, even] at endpoint
  | inr h => exact ⟨h, raw.trans (congrArg auditLabel branch)⟩

private theorem auditMate_not_self (i : Fin auditSize) (t : Fin 12) : i ≠ auditMate i t := by
  intro same
  have ordered : (t.castSucc : Fin 13) < t.succ := by
    change t.val < t.val + 1
    omega
  have coincides := auditMate_start i t
  rw [← same] at coincides
  exact ordered.ne (auditPosition_time_injective i coincides)

private theorem auditMate_opposite (i : Fin auditSize) (t : Fin 12) :
    OppositeNeighbors indexedAuditRows i (auditMate i t)
      (auditPosition i t.val) (auditPosition i (t.val + 1)) := by
  have earlier : (t.castSucc : Fin 13) < t.succ := by change t.val < t.val + 1; omega
  have backward := auditPosition_before (auditMate i t) earlier
  change Before indexedAuditRows (auditMate i t) (auditPosition (auditMate i t) t.val)
    (auditPosition (auditMate i t) (t.val + 1)) at backward
  rw [auditMate_start, auditMate_finish] at backward
  refine ⟨auditMate_not_self i t, auditPosition_before i earlier, backward, ?_⟩
  rintro ⟨mid,left,right,_⟩
  have a := left.2.2
  have b := right.2.2
  change (indexedAuditRows i).idxOf (auditPosition i t.castSucc.val) < _ at a
  change _ < (indexedAuditRows i).idxOf (auditPosition i t.succ.val) at b
  rw [auditPosition_idxOf] at a b
  simp only [Fin.val_castSucc,Fin.val_succ] at a b
  omega

private theorem auditMate_adjacent_ne (i : Fin auditSize) (t : Fin 11) :
    auditMate i t.castSucc ≠ auditMate i t.succ := by
  intro same
  have a := auditMate_finish i t.castSucc
  have b := auditMate_start i t.succ
  rw [same] at a
  have samePosition : auditPosition i t.val = auditPosition i (t.val + 2) := a.symm.trans b
  have coincides : (⟨t.val, by omega⟩ : Fin 13) = ⟨t.val + 2, by omega⟩ :=
    auditPosition_time_injective i samePosition
  have values : t.val = t.val + 2 := congrArg Fin.val coincides
  omega


private def auditRowAtPosition (x : Fin auditSize) (t : ℕ) : Fin auditSize :=
  auditLabel ((auditPrefix t).symm (auditLabel.symm x))

private theorem auditRowAtPosition_hit (x : Fin auditSize) (t : ℕ) :
    auditPosition (auditRowAtPosition x t) t = x := by
  simp [auditPosition,auditRowAtPosition]

private theorem indexedAudit_degree (x : Fin auditSize) :
    (occurrences (fun i => (indexedAuditRows i).toFinset) x).card = 13 := by
  let rowsAtX := occurrences (fun i => (indexedAuditRows i).toFinset) x
  let select (t : Fin 13) : rowsAtX := by
    have on := auditPosition_on (auditRowAtPosition x t.val) t
    rw [auditRowAtPosition_hit] at on
    exact ⟨auditRowAtPosition x t.val, mem_occurrences.mpr (List.mem_toFinset.mpr on)⟩
  have one : Function.Injective select := by
    intro a b same
    have rowsSame : auditRowAtPosition x a.val = auditRowAtPosition x b.val := congrArg Subtype.val same
    apply auditPosition_time_injective (auditRowAtPosition x a.val)
    change auditPosition (auditRowAtPosition x a.val) a.val = auditPosition (auditRowAtPosition x a.val) b.val
    calc
      _ = x := auditRowAtPosition_hit x a.val
      _ = auditPosition (auditRowAtPosition x b.val) b.val := (auditRowAtPosition_hit x b.val).symm
      _ = _ := congrArg (fun row => auditPosition row b.val) rowsSame.symm
  have onto : Function.Surjective select := by
    intro i
    have on : x ∈ indexedAuditRows i.val :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (indexedAuditRows i).toFinset)).mp i.property)
    obtain ⟨t, equal⟩ := List.mem_ofFn.mp on
    refine ⟨t, Subtype.ext ?_⟩
    apply auditPosition_injective t.val
    exact (auditRowAtPosition_hit x t.val).trans equal.symm
  have count := Fintype.card_congr (Equiv.ofBijective select ⟨one,onto⟩)
  simpa only [Fintype.card_fin, Fintype.card_coe, rowsAtX] using count.symm

private theorem indexedAuditMass : (∑ i, (indexedAuditRows i).length) = 13 * auditSize := by
  simp [indexedAuditRows_length,Nat.mul_comm]

private theorem auditGroupCount_pos : 0 < auditGroupCount := Fintype.card_pos

private theorem indexedAuditCaps : frozenListCaps auditSize auditSize (13 * auditSize) indexedAuditRows := by
  have pos : 0 < (auditSize:ℝ) := Nat.cast_pos.mpr (by
    have := auditGroupCount_pos
    change 0 < auditGroupCount + auditGroupCount
    omega)
  have lower : ((13 * auditSize : ℕ):ℝ) / (4 * (auditSize:ℝ)) ≤ (13:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have upper : (13:ℝ) ≤ 4 * ((13 * auditSize : ℕ):ℝ) / (auditSize:ℝ) := by
    apply (le_div_iff₀ pos).mpr
    push_cast
    linarith
  exact ⟨fun v => by simpa only [indexedAudit_degree, Nat.cast_ofNat] using And.intro lower upper,
    fun i => by simpa only [indexedAuditRows_length, Nat.cast_ofNat] using And.intro lower upper⟩

private def auditBranchCells (i : Fin auditSize) : Finset (Fin auditSize) := by
  classical
  exact (indexedAuditRows i).toFinset.filter (fun x => MultipleLaterOppositePartners indexedAuditRows i x)

private theorem audited_left_row_branching (g : AuditGroup) :
    11 ≤ (auditBranchCells (auditLabel (.inl g))).card := by
  classical
  let i := auditLabel (.inl g)
  let interior (t : Fin 11) := auditPosition i (t.val + 1)
  have noRepeat : Function.Injective interior := by
    intro t u same
    have eq := auditPosition_time_injective i (a₁ := (t.succ.castSucc : Fin 13))
      (a₂ := (u.succ.castSucc : Fin 13)) same
    exact Fin.ext (by have h := congrArg Fin.val eq; simpa using h)
  have included (t : Fin 11) : interior t ∈ auditBranchCells i := by
    unfold auditBranchCells
    have left := auditMate_opposite i t.castSucc
    have right := auditMate_opposite i t.succ
    obtain ⟨j,jEq⟩ := auditMate_right_of_left g t.castSucc
    obtain ⟨k,kEq⟩ := auditMate_right_of_left g t.succ
    have jLater : i < auditMate i t.castSucc := by
      rw [jEq]
      exact auditLabel_left_lt_right _ _
    have kLater : i < auditMate i t.succ := by
      rw [kEq]
      exact auditLabel_left_lt_right _ _
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (auditPosition_on i t.succ.castSucc), ?_⟩
    exact ⟨_, _, auditMate_adjacent_ne i t, ⟨jLater, _, Or.inr ⟨left.2.2.1, left.2.1⟩⟩,
      ⟨kLater, _, Or.inl ⟨right.2.1, right.2.2.1⟩⟩⟩
  have cap := card_le_card_of_injOn (s := (univ : Finset (Fin 11))) interior (fun t _ => included t) noRepeat.injOn
  simpa only [card_univ, Fintype.card_fin, i] using cap

set_option maxHeartbeats 800000 in
private theorem indexedAuditBranching_lower :
    11 * auditGroupCount ≤ multipleLaterPartnerCount indexedAuditRows := by
  classical
  let left : AuditGroup ↪ Fin auditSize := ⟨fun g => auditLabel (.inl g),
    fun _ _ h => Sum.inl.inj (auditLabel.injective h)⟩
  let leftRows := (univ : Finset AuditGroup).map left
  let weight (i : Fin auditSize) := (auditBranchCells i).card
  change _ ≤ ∑ i, weight i
  calc
    _ = ∑ _ ∈ leftRows, 11 := by
      rw [sum_const, nsmul_eq_mul, card_map, card_univ]
      exact Nat.mul_comm _ _
    _ ≤ ∑ i ∈ leftRows, weight i := by
      apply sum_le_sum
      intro i on
      obtain ⟨g, _, rfl⟩ := mem_map.mp on
      exact audited_left_row_branching g
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

private theorem indexedAuditOppositeLinks_lower
    (free : HalfBridgeFree (Before indexedAuditRows) 2) :
    12 * auditGroupCount ≤ Nat.card (oppositeLinkGraphOfHalfTwo indexedAuditRows free).edgeSet := by
  classical
  let graph := oppositeLinkGraphOfHalfTwo indexedAuditRows free
  let charge (input : Fin 12 × AuditGroup) : graph.edgeSet := by
    let c := input.1
    let g := input.2
    let x := auditLabel (.inl g)
    let y := auditLabel (.inr (reducedWordPermutation c * g))
    let i := auditRowAtPosition x c.val
    have atX : auditPosition i c.val = x := auditRowAtPosition_hit x c.val
    have atY : auditPosition i (c.val + 1) = y := by
      have atStart : auditPrefix c.val (auditLabel.symm i) = Sum.inl g := by
        have h := auditLabel.injective atX
        exact h
      simp only [auditPosition]
      rw [auditPrefix_succ _ _ c.isLt, atStart]
      rfl
    refine ⟨s(x,y), graph.mem_edgeSet.mpr ⟨i,auditMate i c,?_⟩⟩
    have opposite := auditMate_opposite i c
    rw [atX, atY] at opposite
    exact opposite
  have injective : Function.Injective charge := by
    intro a b eq
    have values : s(auditLabel (.inl a.2),auditLabel (.inr (reducedWordPermutation a.1 * a.2))) =
        s(auditLabel (.inl b.2),auditLabel (.inr (reducedWordPermutation b.1 * b.2))) :=
      congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp values with ⟨left,right⟩ | ⟨cross,_⟩
    · have starts := Sum.inl.inj (auditLabel.injective left)
      have moves := Sum.inr.inj (auditLabel.injective right)
      rw [← starts] at moves
      exact Prod.ext (reducedWordPermutation_injective (by decide) (mul_right_cancel moves)) starts
    · exact (Sum.inl_ne_inr (auditLabel.injective cross)).elim
  have bound := Nat.card_le_card_of_injective charge injective
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,auditGroupCount] using bound

/-- Both the few-link and sparse-branching conditions fail on some
dense full-five-free inputs that already satisfy all four caps. -/
theorem half_five_dense_counterexample_to_link_and_branching_thresholds :
    ∃ n : ℕ, 0 < n ∧ ∃ rows : Fin n → List (Fin n),
      ∃ free : BridgeFree (Before rows) 5,
      (∀ i, (rows i).Nodup) ∧ (∀ i, (rows i).length = 13) ∧
      let M := ∑ i, (rows i).length
      8 * n ≤ M ∧
      11 * M < 24 * Nat.card (oppositeLinkGraphOfHalfTwo rows
        (fun _ h => free.halfFree (h.trans (by decide)))).edgeSet ∧
      M < 10 * multipleLaterPartnerCount rows ∧ frozenListCaps n n M rows := by
  have groupPos := auditGroupCount_pos
  have nPos : 0 < auditSize := by
    change 0 < auditGroupCount + auditGroupCount
    omega
  refine ⟨auditSize,nPos,indexedAuditRows,indexedAuditRows_full_five,
    indexedAuditRows_nodup,indexedAuditRows_length,?_⟩
  dsimp only
  have links := indexedAuditOppositeLinks_lower (fun _ h => indexedAuditRows_full_five.halfFree (h.trans (by decide)))
  have branching := indexedAuditBranching_lower
  rw [indexedAuditMass]
  refine ⟨by omega, ?_, ?_, indexedAuditCaps⟩
  · change 11 * (13 * (auditGroupCount + auditGroupCount)) < _
    omega
  · change 13 * (auditGroupCount + auditGroupCount) < _
    omega

end

end OnlineReachabilityPreservers
