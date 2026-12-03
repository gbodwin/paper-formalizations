import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.FrozenIncidenceCutCleaning
import OnlineReachabilityPreservers.HalfFiveBranchingCleaning
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth
import OnlineReachabilityPreservers.ShortGraphWalkBridgeExclusion

/-! Test the few-link, sparse-branching, and rowwise width-clipping conditions
using fixed color sequences in a high-girth bipartite graph. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

-- A long row has m interior vertices and m + 1 distinct colors.
variable (m : ℕ)

private abbrev AuditGroup := ReducedWordGroup (m + 1) (5 * (m + 1))
private abbrev AuditVertex := (AuditGroup m) ⊕ (AuditGroup m)
private abbrev auditGraph : SimpleGraph (AuditVertex m) :=
  pathIncidenceGraph (reducedWordSupport (size := (m + 1)) (limit := (5 * (m + 1))))

private def auditColorMove (c : Fin (m + 1)) : (AuditVertex m) ≃ (AuditVertex m) :=
  (Equiv.sumCongr (Equiv.mulLeft (reducedWordPermutation c))
    (Equiv.mulLeft (reducedWordPermutation c))).trans (Equiv.sumComm _ _)

private theorem auditColorMove_involutive (c : Fin (m + 1)) : Function.Involutive ((auditColorMove m) c) := by
  intro x
  cases x <;> simp [auditColorMove, ← mul_assoc, reducedWordPermutation_square]

private theorem auditColorMove_adj (c : Fin (m + 1)) (x : (AuditVertex m)) :
    (auditGraph m).Adj x ((auditColorMove m) c x) := by
  cases x with
  | inl g => exact List.mem_ofFn.mpr ⟨c, rfl⟩
  | inr g =>
    apply List.mem_ofFn.mpr
    refine ⟨c, ?_⟩
    change reducedWordPermutation c * (reducedWordPermutation c * g) = g
    rw [← mul_assoc, reducedWordPermutation_square, one_mul]

private theorem auditColorMove_color_injective (x : (AuditVertex m)) :
    Function.Injective (fun c => (auditColorMove m) c x) := by
  intro a b equal
  cases x with
  | inl g =>
    have e := Sum.inr.inj equal
    exact reducedWordPermutation_injective (by omega) (mul_right_cancel e)
  | inr g =>
    have e := Sum.inl.inj equal
    exact reducedWordPermutation_injective (by omega) (mul_right_cancel e)

private def auditPrefixGroup (t : ℕ) : (AuditGroup m) :=
  (((List.finRange (m + 1)).take t).reverse.map reducedWordPermutation).prod

private theorem auditPrefixGroup_succ (t : ℕ) (inside : t < (m + 1)) :
    (auditPrefixGroup m) (t + 1) = reducedWordPermutation ⟨t,inside⟩ * (auditPrefixGroup m) t := by
  have bound : t < (List.finRange (m + 1)).length := by simpa using inside
  simp [auditPrefixGroup, List.take_succ_eq_append_getElem bound]

private def auditPrefix (t : ℕ) : (AuditVertex m) ≃ (AuditVertex m) :=
  let base := Equiv.sumCongr (Equiv.mulLeft ((auditPrefixGroup m) t)) (Equiv.mulLeft ((auditPrefixGroup m) t))
  if t % 2 = 0 then base else base.trans (Equiv.sumComm _ _)

private theorem auditPrefix_succ (x : (AuditVertex m)) (t : ℕ) (inside : t < (m + 1)) :
    (auditPrefix m) (t + 1) x = (auditColorMove m) ⟨t,inside⟩ ((auditPrefix m) t x) := by
  have toggle : (t + 1) % 2 = 0 ↔ t % 2 ≠ 0 := by omega
  by_cases even : t % 2 = 0 <;> cases x <;>
    simp [auditPrefix,auditColorMove,toggle,even,auditPrefixGroup_succ m t inside,mul_assoc]

private theorem auditPrefix_time_injective (x : (AuditVertex m)) :
    Function.Injective (fun t : Fin (m + 2) => (auditPrefix m) t.val x) := by
  have distinct {a b : Fin (m + 2)} (lt : a < b) :
      (auditPrefix m) a.val x ≠ (auditPrefix m) b.val x := by
    intro equal
    let colors := List.finRange (m + 1)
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
      simp [middle, colors, List.length_take, min_eq_left (show b.val ≤ (m + 1) by omega)] at len
      omega
    have small : middle.reverse.length ≤ (5 * (m + 1)) := by
      simp [middle, colors, List.length_take]
      omega
    have noRepeat : middle.reverse.Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange (m + 1)).take.drop)
    have chain : middle.reverse.IsChain (· ≠ ·) := noRepeat.isChain
    have split : (auditPrefixGroup m) b.val =
        (middle.reverse.map reducedWordPermutation).prod * (auditPrefixGroup m) a.val := by
      change ((colors.take b.val).reverse.map reducedWordPermutation).prod = _
      rw [parts, List.reverse_append, List.map_append, List.prod_append]
      rfl
    have projection : (auditPrefixGroup m) a.val * Sum.elim id id x =
        (auditPrefixGroup m) b.val * Sum.elim id id x := by
      have p := congrArg (Sum.elim id id) equal
      cases x <;> by_cases ea : a.val % 2 = 0 <;> by_cases eb : b.val % 2 = 0 <;>
        simpa [auditPrefix, ea, eb] using p
    have identity : (middle.reverse.map (@reducedWordPermutation (m + 1) (5 * (m + 1)))).prod = 1 := by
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

local instance : Fintype (AuditGroup m) := Fintype.ofFinite _

private abbrev auditGroupCount := Fintype.card (AuditGroup m)
private abbrev auditSize := (auditGroupCount m) + (auditGroupCount m)

private noncomputable def auditLabel : (AuditVertex m) ≃ Fin (auditSize m) :=
  (Equiv.sumCongr (Fintype.equivFin (AuditGroup m)) (Fintype.equivFin (AuditGroup m))).trans finSumFinEquiv

private theorem auditLabel_left_lt_right (g h : (AuditGroup m)) :
    (auditLabel m) (.inl g) < (auditLabel m) (.inr h) := by
  change (finSumFinEquiv (Sum.inl (Fintype.equivFin (AuditGroup m) g))).val <
    (finSumFinEquiv (Sum.inr (Fintype.equivFin (AuditGroup m) h))).val
  rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have bound := (Fintype.equivFin (AuditGroup m) g).isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  omega

private noncomputable def auditPosition (i : Fin (auditSize m)) (t : ℕ) : Fin (auditSize m) :=
  (auditLabel m) ((auditPrefix m) t ((auditLabel m).symm i))

private theorem auditPosition_injective (t : ℕ) :
    Function.Injective (fun i => (auditPosition m) i t) :=
  (auditLabel m).injective.comp (((auditPrefix m) t).injective.comp (auditLabel m).symm.injective)

private noncomputable def indexedAuditRows (i : Fin (auditSize m)) : List (Fin (auditSize m)) :=
  List.ofFn (fun t : Fin (m + 2) => (auditPosition m) i t.val)

private theorem indexedAuditRows_length (i : Fin (auditSize m)) : ((indexedAuditRows m) i).length = (m + 2) := by
  simp [indexedAuditRows]

private theorem indexedAuditRows_nodup (i : Fin (auditSize m)) : ((indexedAuditRows m) i).Nodup := by
  apply List.nodup_ofFn.mpr
  have inject := (auditPrefix_time_injective m) ((auditLabel m).symm i)
  exact fun _ _ same => inject ((auditLabel m).injective same)

private noncomputable def indexedAuditGraph : SimpleGraph (Fin (auditSize m)) :=
  (auditGraph m).comap (auditLabel m).symm

private theorem indexedAuditGraph_girth : ((5 * (m + 1) : ℕ) : ℕ∞) < (indexedAuditGraph m).egirth := by
  let iso : (indexedAuditGraph m) ≃g (auditGraph m) := SimpleGraph.Iso.comap (auditLabel m).symm (auditGraph m)
  exact (reducedWordSupport_egirth (m + 1) (5 * (m + 1))).trans_le (SimpleGraph.IsContained.egirth_le ⟨iso.toCopy⟩)

private theorem indexedAuditRows_chain (i : Fin (auditSize m)) :
    ((indexedAuditRows m) i).IsChain (indexedAuditGraph m).Adj := by
  apply List.isChain_ofFn.mpr
  intro t bound
  change (auditGraph m).Adj ((auditLabel m).symm ((auditPosition m) i t))
    ((auditLabel m).symm ((auditPosition m) i (t + 1)))
  simp only [auditPosition, Equiv.symm_apply_apply]
  rw [auditPrefix_succ m _ t (by omega)]
  exact (auditColorMove_adj m) _ _

private theorem indexedAuditRows_nonempty (i : Fin (auditSize m)) : (indexedAuditRows m) i ≠ [] := by
  simp [indexedAuditRows]

private noncomputable def indexedAuditPath (i : Fin (auditSize m)) :
    (indexedAuditGraph m).Walk (((indexedAuditRows m) i).head ((indexedAuditRows_nonempty m) i))
      (((indexedAuditRows m) i).getLast ((indexedAuditRows_nonempty m) i)) :=
  Walk.ofSupport ((indexedAuditRows m) i) ((indexedAuditRows_nonempty m) i) ((indexedAuditRows_chain m) i)

private theorem indexedAuditPath_support (i : Fin (auditSize m)) :
    ((indexedAuditPath m) i).support = (indexedAuditRows m) i :=
  Walk.support_ofSupport _ _

private theorem indexedAuditPath_length (i : Fin (auditSize m)) : ((indexedAuditPath m) i).length = (m + 1) := by
  simp [indexedAuditPath, indexedAuditRows_length]

private theorem indexedAuditPath_simple (i : Fin (auditSize m)) : ((indexedAuditPath m) i).IsPath := by
  rw [Walk.isPath_def, indexedAuditPath_support]
  exact (indexedAuditRows_nodup m) i

private theorem indexedAuditPath_getVert (i : Fin (auditSize m)) {t : ℕ} (within : t < (m + 2)) :
    ((indexedAuditPath m) i).getVert t = (auditPosition m) i t := by
  calc
    _ = ((indexedAuditPath m) i).support[t]'(by rw [indexedAuditPath_support, indexedAuditRows_length]; exact within) :=
      ((indexedAuditPath m) i).getVert_eq_support_getElem (by rw [indexedAuditPath_length]; omega)
    _ = ((indexedAuditRows m) i)[t]'(by rw [indexedAuditRows_length]; exact within) :=
      getElem_congr ((indexedAuditPath_support m) i) rfl
        (by rw [indexedAuditPath_support, indexedAuditRows_length]; exact within)
    _ = _ := List.getElem_ofFn _

private theorem indexedAuditDart_step {i : Fin (auditSize m)} {d : (indexedAuditGraph m).Dart}
    (on : d ∈ ((indexedAuditPath m) i).darts) :
    ∃ t : Fin (m + 1), d.fst = (auditPosition m) i t.val ∧ d.snd = (auditPosition m) i (t.val + 1) := by
  obtain ⟨t, inside, eq⟩ := List.mem_iff_getElem.mp on
  have tSmall : t < (m + 1) := by simpa only [Walk.length_darts, indexedAuditPath_length] using inside
  rw [Walk.darts_getElem_eq_getVert] at eq
  refine ⟨⟨t,tSmall⟩, ?_, ?_⟩
  · rw [← eq]
    exact (indexedAuditPath_getVert m) i (by omega)
  · rw [← eq]
    exact (indexedAuditPath_getVert m) i (by omega)

private theorem indexedAuditDart_unique {i j : Fin (auditSize m)} {d : (indexedAuditGraph m).Dart}
    (onI : d ∈ ((indexedAuditPath m) i).darts) (onJ : d ∈ ((indexedAuditPath m) j).darts) : i = j := by
  obtain ⟨t, fromI, toI⟩ := (indexedAuditDart_step m) onI
  obtain ⟨u, fromJ, toJ⟩ := (indexedAuditDart_step m) onJ
  have origins := fromI.symm.trans fromJ
  have destinations := toI.symm.trans toJ
  have sameStart := (auditLabel m).injective origins
  have sameEnd := (auditLabel m).injective destinations
  rw [auditPrefix_succ m _ _ t.isLt, auditPrefix_succ m _ _ u.isLt, ← sameStart] at sameEnd
  have same : t = u := (auditColorMove_color_injective m) _ sameEnd
  exact (auditPosition_injective m) t.val (same ▸ origins)

private theorem indexedAuditRows_full_five : BridgeFree (Before (indexedAuditRows m)) 5 := by
  apply bridgeFree_of_short_owned_graph_paths (L := (m + 1))
    (fun i d => d ∈ ((indexedAuditPath m) i).darts)
    (fun {_ _ _} h k => (indexedAuditDart_unique m) h k)
  · intro i x y forward
    have step : Before (fun _ : Unit => ((indexedAuditPath m) i).support) () x y := by
      simpa only [SourceAudit.BeforeIn,indexedAuditPath_support] using forward
    obtain ⟨leg, sub⟩ := exists_graph_walk_segment_of_before ((indexedAuditPath m) i) step
    exact ⟨leg, Walk.isPath_of_isSubwalk sub ((indexedAuditPath_simple m) i),
      (Walk.length_le_of_isSubwalk sub).trans_eq ((indexedAuditPath_length m) i), sub.darts_subset⟩
  · exact (indexedAuditGraph_girth m)


private theorem auditPosition_time_injective (i : Fin (auditSize m)) :
    Function.Injective (fun t : Fin (m + 2) => (auditPosition m) i t.val) :=
  List.nodup_ofFn.mp ((indexedAuditRows_nodup m) i)

private theorem auditPosition_on (i : Fin (auditSize m)) (t : Fin (m + 2)) :
    (auditPosition m) i t.val ∈ (indexedAuditRows m) i :=
  List.mem_ofFn.mpr ⟨t, rfl⟩

private theorem auditPosition_idxOf (i : Fin (auditSize m)) (t : Fin (m + 2)) :
    ((indexedAuditRows m) i).idxOf ((auditPosition m) i t.val) = t.val := by
  have inside : t.val < ((indexedAuditRows m) i).length := by
    rw [indexedAuditRows_length]
    exact t.isLt
  simpa only [indexedAuditRows, List.getElem_ofFn] using
    ((indexedAuditRows_nodup m) i).idxOf_getElem t.val inside

private theorem auditPosition_before (i : Fin (auditSize m)) {a b : Fin (m + 2)} (earlier : a < b) :
    Before (indexedAuditRows m) i ((auditPosition m) i a.val) ((auditPosition m) i b.val) :=
  ⟨(auditPosition_on m) i a, (auditPosition_on m) i b, by rwa [(auditPosition_idxOf m), (auditPosition_idxOf m)]⟩

private noncomputable def auditMate (i : Fin (auditSize m)) (t : Fin (m + 1)) : Fin (auditSize m) :=
  (auditLabel m) (((auditPrefix m) t.val).symm ((auditColorMove m) t ((auditPrefix m) t.val ((auditLabel m).symm i))))

private theorem auditMate_start (i : Fin (auditSize m)) (t : Fin (m + 1)) :
    (auditPosition m) ((auditMate m) i t) t.val = (auditPosition m) i (t.val + 1) := by
  simp only [auditPosition,auditMate,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  rw [auditPrefix_succ m _ _ t.isLt]

private theorem auditMate_finish (i : Fin (auditSize m)) (t : Fin (m + 1)) :
    (auditPosition m) ((auditMate m) i t) (t.val + 1) = (auditPosition m) i t.val := by
  simp only [auditPosition,auditMate,Equiv.symm_apply_apply]
  rw [auditPrefix_succ m _ _ t.isLt, Equiv.apply_symm_apply, auditColorMove_involutive]

private theorem auditMate_right_of_left (g : (AuditGroup m)) (t : Fin (m + 1)) :
    ∃ h, (auditMate m) ((auditLabel m) (.inl g)) t = (auditLabel m) (.inr h) := by
  let start := ((auditPrefix m) t.val).symm ((auditColorMove m) t ((auditPrefix m) t.val (.inl g)))
  have endpoint : (auditPrefix m) t.val start = (auditColorMove m) t ((auditPrefix m) t.val (.inl g)) :=
    Equiv.apply_symm_apply _ _
  have raw : (auditMate m) ((auditLabel m) (.inl g)) t = (auditLabel m) start := by
    simp only [auditMate, Equiv.symm_apply_apply, start]
  cases branch : start with
  | inl h =>
    rw [branch] at endpoint
    by_cases even : t.val % 2 = 0 <;> simp [auditPrefix, auditColorMove, even] at endpoint
  | inr h => exact ⟨h, raw.trans (congrArg (auditLabel m) branch)⟩

private theorem auditMate_not_self (i : Fin (auditSize m)) (t : Fin (m + 1)) : i ≠ (auditMate m) i t := by
  intro same
  have ordered : (t.castSucc : Fin (m + 2)) < t.succ := by
    change t.val < t.val + 1
    omega
  have coincides := (auditMate_start m) i t
  rw [← same] at coincides
  exact ordered.ne ((auditPosition_time_injective m) i coincides)

private theorem auditMate_opposite (i : Fin (auditSize m)) (t : Fin (m + 1)) :
    OppositeNeighbors (indexedAuditRows m) i ((auditMate m) i t)
      ((auditPosition m) i t.val) ((auditPosition m) i (t.val + 1)) := by
  have earlier : (t.castSucc : Fin (m + 2)) < t.succ := by change t.val < t.val + 1; omega
  have backward := (auditPosition_before m) ((auditMate m) i t) earlier
  change Before (indexedAuditRows m) ((auditMate m) i t) ((auditPosition m) ((auditMate m) i t) t.val)
    ((auditPosition m) ((auditMate m) i t) (t.val + 1)) at backward
  rw [auditMate_start, auditMate_finish] at backward
  refine ⟨(auditMate_not_self m) i t, (auditPosition_before m) i earlier, backward, ?_⟩
  rintro ⟨mid,left,right,_⟩
  have a := left.2.2
  have b := right.2.2
  change ((indexedAuditRows m) i).idxOf ((auditPosition m) i t.castSucc.val) < _ at a
  change _ < ((indexedAuditRows m) i).idxOf ((auditPosition m) i t.succ.val) at b
  rw [auditPosition_idxOf] at a b
  simp only [Fin.val_castSucc,Fin.val_succ] at a b
  omega

private theorem auditMate_adjacent_ne (i : Fin (auditSize m)) (t : Fin m) :
    (auditMate m) i t.castSucc ≠ (auditMate m) i t.succ := by
  intro same
  have a := (auditMate_finish m) i t.castSucc
  have b := (auditMate_start m) i t.succ
  rw [same] at a
  have samePosition : (auditPosition m) i t.val = (auditPosition m) i (t.val + 2) := a.symm.trans b
  have coincides : (⟨t.val, by omega⟩ : Fin (m + 2)) = ⟨t.val + 2, by omega⟩ :=
    (auditPosition_time_injective m) i samePosition
  have values : t.val = t.val + 2 := congrArg Fin.val coincides
  omega


private def auditRowAtPosition (x : Fin (auditSize m)) (t : ℕ) : Fin (auditSize m) :=
  (auditLabel m) (((auditPrefix m) t).symm ((auditLabel m).symm x))

private theorem auditRowAtPosition_hit (x : Fin (auditSize m)) (t : ℕ) :
    (auditPosition m) ((auditRowAtPosition m) x t) t = x := by
  simp [auditPosition,auditRowAtPosition]

private def auditPrefixRows (w : ℕ) (i : Fin (auditSize m)) : List (Fin (auditSize m)) :=
  List.ofFn (fun t : Fin w => auditPosition m i t.val)

private theorem auditPrefixRows_sublist {w : ℕ} (width : w ≤ m + 2) (i : Fin (auditSize m)) :
    (auditPrefixRows m w i).Sublist (indexedAuditRows m i) := by
  rw [show auditPrefixRows m w i = (indexedAuditRows m i).take w by
    apply List.ext_getElem
    · simp [auditPrefixRows, indexedAuditRows_length, min_eq_left width]
    · intro j shorter original
      simp only [auditPrefixRows, indexedAuditRows, List.getElem_ofFn, List.getElem_take]]
  exact List.take_sublist _ _

private theorem auditPrefixRows_degree {w : ℕ} (width : w ≤ m + 2) (x : Fin (auditSize m)) :
    (occurrences (fun i => ((auditPrefixRows m w) i).toFinset) x).card = (w) := by
  let rowsAtX := occurrences (fun i => ((auditPrefixRows m w) i).toFinset) x
  let select (t : Fin w) : rowsAtX := by
    have on : auditPosition m (auditRowAtPosition m x t.val) t.val ∈
        auditPrefixRows m w (auditRowAtPosition m x t.val) := List.mem_ofFn.mpr ⟨t, rfl⟩
    rw [auditRowAtPosition_hit] at on
    exact ⟨(auditRowAtPosition m) x t.val, mem_occurrences.mpr (List.mem_toFinset.mpr on)⟩
  have one : Function.Injective select := by
    intro a b same
    have rowsSame : (auditRowAtPosition m) x a.val = (auditRowAtPosition m) x b.val := congrArg Subtype.val same
    apply Fin.ext
    suffices h : a.castLE width = b.castLE width by exact congrArg (fun t : Fin (m + 2) => t.val) h
    apply (auditPosition_time_injective m) ((auditRowAtPosition m) x a.val)
    change (auditPosition m) ((auditRowAtPosition m) x a.val) a.val = (auditPosition m) ((auditRowAtPosition m) x a.val) b.val
    calc
      _ = x := (auditRowAtPosition_hit m) x a.val
      _ = (auditPosition m) ((auditRowAtPosition m) x b.val) b.val := ((auditRowAtPosition_hit m) x b.val).symm
      _ = _ := congrArg (fun row => (auditPosition m) row b.val) rowsSame.symm
  have onto : Function.Surjective select := by
    intro i
    have on : x ∈ (auditPrefixRows m w) i.val :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun i => ((auditPrefixRows m w) i).toFinset)).mp i.property)
    obtain ⟨t, equal⟩ := List.mem_ofFn.mp on
    refine ⟨t, Subtype.ext ?_⟩
    apply (auditPosition_injective m) t.val
    exact ((auditRowAtPosition_hit m) x t.val).trans equal.symm
  have count := Fintype.card_congr (Equiv.ofBijective select ⟨one,onto⟩)
  simpa only [Fintype.card_fin, Fintype.card_coe, rowsAtX] using count.symm

private theorem indexedAudit_degree (x : Fin (auditSize m)) :
    (occurrences (fun i => (indexedAuditRows m i).toFinset) x).card = m + 2 :=
  auditPrefixRows_degree m le_rfl x

private theorem auditPosition_zero (i : Fin (auditSize m)) : auditPosition m i 0 = i := by
  simp [auditPosition, auditPrefix, auditPrefixGroup]

private theorem indexedAuditRows_injective : Function.Injective (indexedAuditRows m) := by
  intro i j same
  have equal := congrArg List.head? same
  simpa [indexedAuditRows, List.ofFn_succ, auditPosition_zero] using equal

private theorem indexedAuditMass : (∑ i, ((indexedAuditRows m) i).length) = (m + 2) * (auditSize m) := by
  simp [indexedAuditRows_length,Nat.mul_comm]

private theorem auditGroupCount_pos : 0 < (auditGroupCount m) := Fintype.card_pos

private def auditBranchCells (i : Fin (auditSize m)) : Finset (Fin (auditSize m)) := by
  classical
  exact ((indexedAuditRows m) i).toFinset.filter (fun x => MultipleLaterOppositePartners (indexedAuditRows m) i x)

private theorem audited_left_row_branching (g : (AuditGroup m)) :
    m ≤ ((auditBranchCells m) ((auditLabel m) (.inl g))).card := by
  classical
  let i := (auditLabel m) (.inl g)
  let interior (t : Fin m) := (auditPosition m) i (t.val + 1)
  have noRepeat : Function.Injective interior := by
    intro t u same
    have eq := (auditPosition_time_injective m) i (a₁ := (t.succ.castSucc : Fin (m + 2)))
      (a₂ := (u.succ.castSucc : Fin (m + 2))) same
    exact Fin.ext (by have h := congrArg Fin.val eq; simpa using h)
  have included (t : Fin m) : interior t ∈ (auditBranchCells m) i := by
    unfold auditBranchCells
    have left := (auditMate_opposite m) i t.castSucc
    have right := (auditMate_opposite m) i t.succ
    obtain ⟨j,jEq⟩ := (auditMate_right_of_left m) g t.castSucc
    obtain ⟨k,kEq⟩ := (auditMate_right_of_left m) g t.succ
    have jLater : i < (auditMate m) i t.castSucc := by
      rw [jEq]
      exact (auditLabel_left_lt_right m) _ _
    have kLater : i < (auditMate m) i t.succ := by
      rw [kEq]
      exact (auditLabel_left_lt_right m) _ _
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ((auditPosition_on m) i t.succ.castSucc), ?_⟩
    exact ⟨_, _, (auditMate_adjacent_ne m) i t, ⟨jLater, _, Or.inr ⟨left.2.2.1, left.2.1⟩⟩,
      ⟨kLater, _, Or.inl ⟨right.2.1, right.2.2.1⟩⟩⟩
  have cap := card_le_card_of_injOn (s := (univ : Finset (Fin m))) interior (fun t _ => included t) noRepeat.injOn
  simpa only [card_univ, Fintype.card_fin, i] using cap

set_option maxHeartbeats 800000 in
private theorem indexedAuditBranching_lower :
    m * (auditGroupCount m) ≤ multipleLaterPartnerCount (indexedAuditRows m) := by
  classical
  let left : (AuditGroup m) ↪ Fin (auditSize m) := ⟨fun g => (auditLabel m) (.inl g),
    fun _ _ h => Sum.inl.inj ((auditLabel m).injective h)⟩
  let leftRows := (univ : Finset (AuditGroup m)).map left
  let weight (i : Fin (auditSize m)) := ((auditBranchCells m) i).card
  change _ ≤ ∑ i, weight i
  calc
    _ = ∑ _ ∈ leftRows, m := by
      rw [sum_const, nsmul_eq_mul, card_map, card_univ]
      exact Nat.mul_comm _ _
    _ ≤ ∑ i ∈ leftRows, weight i := by
      apply sum_le_sum
      intro i on
      obtain ⟨g, _, rfl⟩ := mem_map.mp on
      exact (audited_left_row_branching m) g
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

private theorem indexedAuditOppositeLinks_lower
    (free : HalfBridgeFree (Before (indexedAuditRows m)) 2) :
    (m + 1) * (auditGroupCount m) ≤ Nat.card (oppositeLinkGraphOfHalfTwo (indexedAuditRows m) free).edgeSet := by
  classical
  let graph := oppositeLinkGraphOfHalfTwo (indexedAuditRows m) free
  let charge (input : Fin (m + 1) × (AuditGroup m)) : graph.edgeSet := by
    let c := input.1
    let g := input.2
    let x := (auditLabel m) (.inl g)
    let y := (auditLabel m) (.inr (reducedWordPermutation c * g))
    let i := (auditRowAtPosition m) x c.val
    have atX : (auditPosition m) i c.val = x := (auditRowAtPosition_hit m) x c.val
    have atY : (auditPosition m) i (c.val + 1) = y := by
      have atStart : (auditPrefix m) c.val ((auditLabel m).symm i) = Sum.inl g := by
        have h := (auditLabel m).injective atX
        exact h
      simp only [auditPosition]
      rw [auditPrefix_succ m _ _ c.isLt, atStart]
      rfl
    refine ⟨s(x,y), graph.mem_edgeSet.mpr ⟨i,(auditMate m) i c,?_⟩⟩
    have opposite := (auditMate_opposite m) i c
    rw [atX, atY] at opposite
    exact opposite
  have injective : Function.Injective charge := by
    intro a b eq
    have values : s((auditLabel m) (.inl a.2),(auditLabel m) (.inr (reducedWordPermutation a.1 * a.2))) =
        s((auditLabel m) (.inl b.2),(auditLabel m) (.inr (reducedWordPermutation b.1 * b.2))) :=
      congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp values with ⟨left,right⟩ | ⟨cross,_⟩
    · have starts := Sum.inl.inj ((auditLabel m).injective left)
      have moves := Sum.inr.inj ((auditLabel m).injective right)
      rw [← starts] at moves
      exact Prod.ext (reducedWordPermutation_injective (by omega) (mul_right_cancel moves)) starts
    · exact (Sum.inl_ne_inr ((auditLabel m).injective cross)).elim
  have bound := Nat.card_le_card_of_injective charge injective
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,auditGroupCount] using bound


private theorem indexedAuditCaps : frozenListCaps (auditSize 11) (auditSize 11) (13 * (auditSize 11)) (indexedAuditRows 11) := by
  have pos : 0 < ((auditSize 11):ℝ) := Nat.cast_pos.mpr (by
    have := (auditGroupCount_pos 11)
    change 0 < (auditGroupCount 11) + (auditGroupCount 11)
    omega)
  have lower : ((13 * (auditSize 11) : ℕ):ℝ) / (4 * ((auditSize 11):ℝ)) ≤ (13:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have upper : (13:ℝ) ≤ 4 * ((13 * (auditSize 11) : ℕ):ℝ) / ((auditSize 11):ℝ) := by
    apply (le_div_iff₀ pos).mpr
    push_cast
    linarith
  exact ⟨fun v => by simpa only [indexedAudit_degree, Nat.cast_ofNat, show 11 + 2 = (13 : ℕ) by decide] using And.intro lower upper,
    fun i => by simpa only [indexedAuditRows_length, Nat.cast_ofNat, show 11 + 2 = (13 : ℕ) by decide] using And.intro lower upper⟩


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
  have groupPos := (auditGroupCount_pos 11)
  have nPos : 0 < (auditSize 11) := by
    change 0 < (auditGroupCount 11) + (auditGroupCount 11)
    omega
  refine ⟨(auditSize 11),nPos,(indexedAuditRows 11),(indexedAuditRows_full_five 11),
    (indexedAuditRows_nodup 11),(indexedAuditRows_length 11),?_⟩
  dsimp only
  have links := (indexedAuditOppositeLinks_lower 11) (fun _ h => (indexedAuditRows_full_five 11).halfFree (h.trans (by decide)))
  have branching := (indexedAuditBranching_lower 11)
  rw [indexedAuditMass]
  refine ⟨by omega, ?_, ?_, indexedAuditCaps⟩
  · change 11 * (13 * ((auditGroupCount 11) + (auditGroupCount 11))) < _
    omega
  · change 13 * ((auditGroupCount 11) + (auditGroupCount 11)) < _
    omega


-- The short rows form a separate directed bipartite graph. There is
-- one row per arc, and no two rows can concatenate.
private def shortRows (n : ℕ) (i : Fin (9 * n)) : List (Fin (9 + n)) :=
  let pair := finProdFinEquiv.symm i
  [pair.1.castAdd n, pair.2.natAdd 9]

private theorem shortRows_well (n : ℕ) (i : Fin (9 * n)) :
    shortRows n i ≠ [] ∧ (shortRows n i).Nodup := by
  have separate : (finProdFinEquiv.symm i).1.castAdd n ≠ (finProdFinEquiv.symm i).2.natAdd 9 := by
    intro same
    have values := congrArg Fin.val same
    simp only [Fin.val_castAdd, Fin.val_natAdd] at values
    have bound := (finProdFinEquiv.symm i).1.isLt
    omega
  exact ⟨by simp [shortRows], List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using separate, by simp⟩⟩

private theorem shortRows_distinct (n : ℕ) : Function.Injective (shortRows n) := by
  intro i j same
  simp only [shortRows, List.cons.injEq, and_true] at same
  apply finProdFinEquiv.symm.injective
  exact Prod.ext (Fin.castAdd_injective _ _ same.1) (Fin.natAdd_injective _ _ same.2)

private theorem shortRows_step {n : ℕ} {i : Fin (9 * n)} {x y : Fin (9 + n)}
    (step : Before (shortRows n) i x y) :
    x = (finProdFinEquiv.symm i).1.castAdd n ∧ y = (finProdFinEquiv.symm i).2.natAdd 9 := by
  have a := step.1
  have b := step.2.1
  simp only [shortRows, List.mem_cons, List.not_mem_nil, or_false] at a b
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · exact (listBefore_ne step rfl).elim
  · exact ⟨rfl, rfl⟩
  · have ordered := step.2.2
    simp [shortRows] at ordered
  · exact (listBefore_ne step rfl).elim

private theorem shortRows_full (n : ℕ) : BridgeFree (Before (shortRows n)) 5 := by
  intro k _
  refine ⟨fun b => ?_⟩
  have initial := shortRows_step (b.arcStep 0)
  cases k with
  | zero =>
    have river := shortRows_step b.riverStep
    apply b.river_ne_arc 0
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (Fin.castAdd_injective _ _ (river.1.symm.trans initial.1))
      (Fin.natAdd_injective _ _ (river.2.symm.trans initial.2))
  | succ k =>
    have second := shortRows_step (b.arcStep 1)
    have across := congrArg Fin.val (initial.2.symm.trans second.1)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at across
    have bound := (finProdFinEquiv.symm (b.arc 1)).1.isLt
    omega

private theorem padded_left_row {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (i : Fin p) :
    finSumListRows left right (i.castAdd q) = (left i).map (Fin.castAdd v) := by
  have decode := finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin p ⊕ Fin q)
  rw [finSumFinEquiv_apply_left] at decode
  simp [finSumListRows, decode, sumListRows, List.map_map, Function.comp_def]

private theorem padded_right_row {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (i : Fin q) :
    finSumListRows left right (i.natAdd p) = (right i).map (Fin.natAdd n) := by
  have decode := finSumFinEquiv.symm_apply_apply (Sum.inr i : Fin p ⊕ Fin q)
  rw [finSumFinEquiv_apply_right] at decode
  simp [finSumListRows, decode, sumListRows, List.map_map, Function.comp_def]

private theorem padded_left_before {n p v q : ℕ} {left : Fin p → List (Fin n)}
    {right : Fin q → List (Fin v)} (simple : ∀ i, (left i).Nodup)
    {i : Fin p} {x y : Fin n} :
    Before (finSumListRows left right) (i.castAdd q) (x.castAdd v) (y.castAdd v) ↔
      Before left i x y := by
  have code := padded_left_row left right i
  constructor
  · intro step
    have mapped : Before (fun j => (left j).map (Fin.castAdd v)) i (x.castAdd v) (y.castAdd v) := by
      simpa only [SourceAudit.BeforeIn, code] using step
    let project : Fin (n + v) → Fin n := Sum.elim id (fun _ => x) ∘ finSumFinEquiv.symm
    have leftInverse : Function.LeftInverse project (Fin.castAdd v) := by
      intro j
      have same := finSumFinEquiv.symm_apply_apply (Sum.inl j : Fin n ⊕ Fin v)
      rw [finSumFinEquiv_apply_left] at same
      simp [project, same]
    have restore : ((left i).map (Fin.castAdd v)).map project = left i := by
      rw [List.map_map]
      have cancel : project ∘ Fin.castAdd v = id := funext leftInverse
      rw [cancel, List.map_id]
    simpa only [SourceAudit.BeforeIn, restore, leftInverse x, leftInverse y] using
      listBefore_map project (restore.symm ▸ simple i) mapped
  · intro step
    simpa only [SourceAudit.BeforeIn, code] using
      listBefore_map (Fin.castAdd v) ((simple i).map (Fin.castAdd_injective _ _)) step

private theorem padded_left_opposite {n p v q : ℕ} {left : Fin p → List (Fin n)}
    {right : Fin q → List (Fin v)} (simple : ∀ i, (left i).Nodup)
    {i j : Fin p} {x y : Fin n} (opposite : OppositeNeighbors left i j x y) :
    OppositeNeighbors (finSumListRows left right) (i.castAdd q) (j.castAdd q)
      (x.castAdd v) (y.castAdd v) := by
  refine ⟨fun same => opposite.1 (Fin.castAdd_injective _ _ same),
    (padded_left_before simple).mpr opposite.2.1,
    (padded_left_before simple).mpr opposite.2.2.1, ?_⟩
  rintro ⟨z, xz, zy, common⟩
  rw [padded_left_row] at common
  obtain ⟨w, on, rfl⟩ := List.mem_map.mp common
  exact opposite.2.2.2 ⟨w, (padded_left_before simple).mp xz,
    (padded_left_before simple).mp zy, on⟩

private theorem padded_opposite_links {n p v q : ℕ} {left : Fin p → List (Fin n)}
    {right : Fin q → List (Fin v)} (simple : ∀ i, (left i).Nodup)
    (freeLeft : HalfBridgeFree (Before left) 2)
    (freeUnion : HalfBridgeFree (Before (finSumListRows left right)) 2) :
    Nat.card (oppositeLinkGraphOfHalfTwo left freeLeft).edgeSet ≤
      Nat.card (oppositeLinkGraphOfHalfTwo (finSumListRows left right) freeUnion).edgeSet := by
  let link : (oppositeLinkGraphOfHalfTwo left freeLeft).edgeSet →
      (oppositeLinkGraphOfHalfTwo (finSumListRows left right) freeUnion).edgeSet :=
    fun e => ⟨e.val.map (Fin.castAdd v), by
      rcases e with ⟨⟨x,y⟩, on⟩
      obtain ⟨i,j,opp⟩ := (oppositeLinkGraphOfHalfTwo left freeLeft).mem_edgeSet.mp on
      exact (oppositeLinkGraphOfHalfTwo _ freeUnion).mem_edgeSet.mpr
        ⟨_, _, padded_left_opposite simple opp⟩⟩
  apply Nat.card_le_card_of_injective link
  intro e f same
  exact Subtype.ext (Sym2.map.injective (Fin.castAdd_injective _ _) (congrArg Subtype.val same))

private theorem padded_branching {n p v q : ℕ} {left : Fin p → List (Fin n)}
    {right : Fin q → List (Fin v)} (simple : ∀ i, (left i).Nodup) :
    multipleLaterPartnerCount left ≤ multipleLaterPartnerCount (finSumListRows left right) := by
  classical
  let union := finSumListRows left right
  let cells (i : Fin p) := (left i).toFinset.filter (MultipleLaterOppositePartners left i)
  let paddedCells (i : Fin (p + q)) := (union i).toFinset.filter (MultipleLaterOppositePartners union i)
  have count (i : Fin p) : (cells i).card ≤ (paddedCells (i.castAdd q)).card := by
    apply card_le_card_of_injOn (Fin.castAdd v) _ (Fin.castAdd_injective _ _).injOn
    intro x on
    obtain ⟨member, j, k, diff, ⟨jl, a, jo⟩, ⟨kl, b, ko⟩⟩ := mem_filter.mp on
    have move {j : Fin p} {y : Fin n}
        (op : (Before left i x y ∧ Before left j y x) ∨
          (Before left j x y ∧ Before left i y x)) :
        (Before union (i.castAdd q) (x.castAdd v) (y.castAdd v) ∧
          Before union (j.castAdd q) (y.castAdd v) (x.castAdd v)) ∨
        (Before union (j.castAdd q) (x.castAdd v) (y.castAdd v) ∧
          Before union (i.castAdd q) (y.castAdd v) (x.castAdd v)) := by
      rcases op with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨(padded_left_before simple).mpr h₁, (padded_left_before simple).mpr h₂⟩
      · exact Or.inr ⟨(padded_left_before simple).mpr h₁, (padded_left_before simple).mpr h₂⟩
    apply mem_filter.mpr
    refine ⟨?_, j.castAdd q, k.castAdd q, fun same => diff (Fin.castAdd_injective _ _ same),
      ⟨jl, a.castAdd v, move jo⟩, ⟨kl, b.castAdd v, move ko⟩⟩
    simpa only [union, padded_left_row, List.mem_toFinset] using
      List.mem_map_of_mem (f := Fin.castAdd v) (List.mem_toFinset.mp member)
  change ∑ i, (cells i).card ≤ ∑ i, (paddedCells i).card
  rw [Fin.sum_univ_add]
  exact (sum_le_sum fun i _ => count i).trans (Nat.le_add_right _ _)


private abbrev longSize := auditSize 220

private def unevenRows : Fin (longSize + 9 * longSize) → List (Fin (longSize + (9 + longSize))) :=
  finSumListRows (indexedAuditRows 220) (shortRows longSize)

private theorem unevenRows_full :
    Function.Injective unevenRows ∧ (∀ i, unevenRows i ≠ [] ∧ (unevenRows i).Nodup) ∧
      BridgeFree (Before unevenRows) 5 ∧ (∑ i, (unevenRows i).length) = 240 * longSize := by
  obtain ⟨distinct, well, free, mass⟩ := finSumListRows_full
    (indexedAuditRows 220) (shortRows longSize) (indexedAuditRows_injective 220)
    (shortRows_distinct longSize)
    (fun i => ⟨indexedAuditRows_nonempty 220 i, indexedAuditRows_nodup 220 i⟩)
    (shortRows_well longSize) (indexedAuditRows_full_five 220) (shortRows_full longSize)
  refine ⟨distinct, well, free, ?_⟩
  change _ = _ at mass
  rw [indexedAuditMass] at mass
  simp only [shortRows, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at mass
  have h : (∑ i, (unevenRows i).length) = 222 * longSize + (9 * longSize) * 2 := mass
  omega

private theorem unevenRows_width :
    4 * ((240 * longSize : ℕ) : ℝ) / ((longSize + 9 * longSize : ℕ) : ℝ) = 96 := by
  have nPos : 0 < (longSize : ℝ) := by
    apply Nat.cast_pos.mpr
    have := auditGroupCount_pos 220
    change 0 < auditGroupCount 220 + auditGroupCount 220
    omega
  apply (div_eq_iff (by push_cast; positivity)).mpr
  push_cast
  ring

private theorem unevenRows_clipping {cut : Fin (longSize + 9 * longSize) →
    List (Fin (longSize + (9 + longSize)))}
    (sub : ∀ i, (cut i).Sublist (unevenRows i))
    (upper : ∀ i, ((cut i).length : ℝ) ≤ 4 * ((240 * longSize : ℕ) : ℝ) /
        ((longSize + 9 * longSize : ℕ) : ℝ)) :
    (∑ i, (cut i).length) ≤ 114 * longSize := by
  rw [Fin.sum_univ_add]
  have long : (∑ i : Fin longSize, (cut (i.castAdd (9 * longSize))).length) ≤ 96 * longSize := by
    calc
      _ ≤ ∑ _ : Fin longSize, 96 := sum_le_sum fun i _ => by
        have cap := upper (i.castAdd (9 * longSize))
        rw [unevenRows_width] at cap
        exact_mod_cast cap
      _ = _ := by simp [Nat.mul_comm]
  have short : (∑ i : Fin (9 * longSize), (cut (i.natAdd longSize)).length) ≤ 18 * longSize := by
    calc
      _ ≤ ∑ _ : Fin (9 * longSize), 2 := sum_le_sum fun i _ => by
        have bound := (sub (i.natAdd longSize)).length_le
        simpa only [unevenRows, padded_right_row, List.length_map, shortRows, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.reduceAdd] using bound
      _ = _ := by simp; omega
  omega

private theorem unevenRows_witness :
    ∃ kept : Fin longSize → List (Fin longSize),
      Function.Injective kept ∧ (∀ i, kept i ≠ [] ∧ (kept i).Nodup) ∧ BridgeFree (Before kept) 5 ∧
      (∀ i, ((kept i).map (Fin.castAdd (9 + longSize))).Sublist
        (unevenRows (i.castAdd (9 * longSize)))) ∧
      frozenListCaps (longSize + (9 + longSize)) (longSize + 9 * longSize)
        (240 * longSize) kept ∧ (∑ i, (kept i).length) = 96 * longSize := by
  let kept := auditPrefixRows 220 96
  have sub : ∀ i, (kept i).Sublist (indexedAuditRows 220 i) :=
    auditPrefixRows_sublist 220 (by decide)
  have length (i : Fin longSize) : (kept i).length = 96 := by simp only [kept, auditPrefixRows, List.length_ofFn]
  have degree (x : Fin longSize) : (occurrences (fun i => (kept i).toFinset) x).card = 96 :=
    auditPrefixRows_degree 220 (by decide) x
  have nLarge : 2 ≤ (longSize : ℝ) := by
    have h : 2 ≤ longSize := by
      have := auditGroupCount_pos 220
      change 2 ≤ auditGroupCount 220 + auditGroupCount 220
      omega
    exact_mod_cast h
  change 2 ≤ ((auditGroupCount 220 + auditGroupCount 220 : ℕ) : ℝ) at nLarge
  push_cast at nLarge
  refine ⟨kept, ?_, ?_, ?_, ?_, ?_, by simp [length, Nat.mul_comm]⟩
  · intro i j same
    have first (r : Fin longSize) : (kept r).head? = some r := by
      change (List.ofFn (fun t : Fin (95 + 1) => auditPosition 220 r t.val)).head? = some r
      rw [List.ofFn_succ]
      exact congrArg some (auditPosition_zero 220 r)
    exact Option.some.inj ((first i).symm.trans ((congrArg List.head? same).trans (first j)))
  · intro i
    exact ⟨by intro empty; have := length i; simp [empty] at this, (sub i).nodup (indexedAuditRows_nodup 220 i)⟩
  · intro d size
    refine ⟨fun b => (indexedAuditRows_full_five 220 size).false ?_⟩
    exact b.mapPaths id Function.injective_id (fun i _ _ h => listBefore_of_sublist (indexedAuditRows_nodup 220 i) (sub i) h)
  · intro i
    rw [unevenRows, padded_left_row]
    exact (sub i).map _
  · constructor
    · intro x
      rw [degree]
      norm_num only [Nat.cast_ofNat]
      constructor
      · apply (div_le_iff₀ (by push_cast; positivity)).mpr
        push_cast
        linarith
      · apply (le_div_iff₀ (by push_cast; positivity)).mpr
        push_cast
        linarith
    · intro i
      rw [length, unevenRows_width]
      refine ⟨?_, le_rfl⟩
      apply (div_le_iff₀ (by push_cast; positivity)).mpr
      push_cast
      linarith

/-- The two opposite-incidence tests and the half-mass rowwise clipping test
can all fail on a dense literal full-five-free system. Nevertheless a
subfamily of row prefixes keeps two fifths of the input mass and satisfies
the original-average caps within both original budgets. -/
theorem half_five_dense_counterexample_to_both_counting_tests_and_half_clipping :
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ rows : Fin p → List (Fin n),
      ∃ free : BridgeFree (Before rows) 5,
      Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
      let M := ∑ i, (rows i).length
      8 * n ≤ M ∧ 8 * p ≤ M ∧
      11 * M < 24 * Nat.card (oppositeLinkGraphOfHalfTwo rows
        (fun _ h => free.halfFree (h.trans (by decide)))).edgeSet ∧
      M < 10 * multipleLaterPartnerCount rows ∧
      (∀ cut : Fin p → List (Fin n), (∀ i, (cut i).Sublist (rows i)) →
        (∀ i, ((cut i).length : ℝ) ≤ 4 * (M : ℝ) / (p : ℝ)) →
        2 * (∑ i, (cut i).length) < M) ∧
      ∃ q : ℕ, ∃ vn : q ≤ n, ∃ rp : q ≤ p, ∃ kept : Fin q → List (Fin q),
        Function.Injective kept ∧ (∀ i, kept i ≠ [] ∧ (kept i).Nodup) ∧
        BridgeFree (Before kept) 5 ∧
        (∀ i, ((kept i).map (Fin.castLE vn)).Sublist (rows (i.castLE rp))) ∧
        frozenListCaps n p M kept ∧ 5 * (∑ i, (kept i).length) = 2 * M := by
  have gPos := auditGroupCount_pos 220
  have nPos : 0 < longSize := by change 0 < auditGroupCount 220 + auditGroupCount 220; omega
  obtain ⟨distinct, well, free, mass⟩ := unevenRows_full
  refine ⟨longSize + (9 + longSize), longSize + 9 * longSize, by omega, by omega,
    unevenRows, free, distinct, well, ?_⟩
  dsimp only
  rw [mass]
  have leftHalf : HalfBridgeFree (Before (indexedAuditRows 220)) 2 :=
    fun _ h => (indexedAuditRows_full_five 220).halfFree (h.trans (by decide))
  have unionHalf : HalfBridgeFree (Before unevenRows) 2 :=
    fun _ h => free.halfFree (h.trans (by decide))
  have edges : 221 * auditGroupCount 220 ≤ Nat.card
      (oppositeLinkGraphOfHalfTwo unevenRows unionHalf).edgeSet :=
    (indexedAuditOppositeLinks_lower 220 leftHalf).trans
      (padded_opposite_links (right := shortRows longSize) (indexedAuditRows_nodup 220) leftHalf unionHalf)
  have branches : 220 * auditGroupCount 220 ≤ multipleLaterPartnerCount unevenRows :=
    (indexedAuditBranching_lower 220).trans
      (padded_branching (right := shortRows longSize) (indexedAuditRows_nodup 220))
  have linksLarge : 11 * (240 * longSize) < 24 * Nat.card (oppositeLinkGraphOfHalfTwo
      unevenRows unionHalf).edgeSet := by
    change 11 * (240 * (auditGroupCount 220 + auditGroupCount 220)) < _
    omega
  have branchesLarge : 240 * longSize < 10 * multipleLaterPartnerCount unevenRows := by
    change 240 * (auditGroupCount 220 + auditGroupCount 220) < _
    omega
  refine ⟨by omega, by omega, linksLarge, branchesLarge, ?_, ?_⟩
  · intro cut sub upper
    have bound := unevenRows_clipping sub upper
    omega
  · obtain ⟨kept, injective, valid, noBridge, sub, caps, keptMass⟩ := unevenRows_witness
    refine ⟨longSize, by omega, by omega, kept, injective, valid, noBridge, ?_, caps, by omega⟩
    intro i
    exact sub i

private theorem uneven_long_group_large : 868 ≤ Nat.card (ReducedWordGroup 221 1105) := by
  let low (a : Fin 4) : Fin 221 := Fin.castAdd 217 a
  let high (b : Fin 217) : Fin 221 := Fin.natAdd 4 b
  let letter (c : Fin 221) := reducedWordPermutation (limit := 1105) c
  let encode (x : Fin 4 × Fin 217) : ReducedWordGroup 221 1105 :=
    letter (low x.1) * letter (high x.2)
  have apart (a : Fin 4) (b : Fin 217) : low a ≠ high b := by
    intro same
    have eq := congrArg Fin.val same
    change a.val = 4 + b.val at eq
    have bound := a.isLt
    omega
  have injective : Function.Injective encode := by
    intro x y equal
    change letter (low x.1) * letter (high x.2) = letter (low y.1) * letter (high y.2) at equal
    have bSame : high x.2 = high y.2 := by
      by_contra diff
      let word := [low x.1, high x.2, high y.2, low y.1]
      have chain : word.IsChain (· ≠ ·) := by
        simp [word, List.isChain_cons, apart, diff, Ne.symm (apart y.1 y.2)]
      have identity : (word.map letter).prod = 1 := by
        change letter (low x.1) * (letter (high x.2) *
          (letter (high y.2) * (letter (low y.1) * 1))) = 1
        calc
          _ = (letter (low x.1) * letter (high x.2)) * letter (high y.2) * letter (low y.1) := by
            simp [mul_assoc]
          _ = letter (low y.1) * (letter (high y.2) * letter (high y.2)) * letter (low y.1) := by
            rw [equal]
            simp only [mul_assoc]
          _ = _ := by simp [letter, reducedWordPermutation_square]
      exact reducedWordPermutation_prod_ne_one word (by simp [word]) (by simp [word]) chain identity
    rw [bSame] at equal
    have aSame := reducedWordPermutation_injective (limit := 1105) (by decide) (mul_right_cancel equal)
    exact Prod.ext ((Fin.castAdd_injective 4 217) aSame) ((Fin.natAdd_injective 217 4) bSame)
  have size := Nat.card_le_card_of_injective encode injective
  simpa only [Nat.card_prod, Nat.card_fin, Nat.reduceMul] using size


private theorem castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.castAdd b ≠ j.natAdd a := by
  intro same
  have values := congrArg Fin.val same
  simp only [Fin.val_castAdd, Fin.val_natAdd] at values
  have bound := i.isLt
  omega

private def trimShortSources (n D : ℕ) (i : Fin (9 * n)) : List (Fin (9 + n)) :=
  let pair := finProdFinEquiv.symm i
  if pair.2.val < D then shortRows n i else [pair.2.natAdd 9]

private theorem trimShortSources_sublist (n D : ℕ) (i : Fin (9 * n)) :
    (trimShortSources n D i).Sublist (shortRows n i) := by
  dsimp only [trimShortSources]
  split
  · exact List.Sublist.refl _
  · exact List.Sublist.cons _ (List.Sublist.refl _)

private theorem trimShortSources_source_mem {n D : ℕ} (i : Fin (9 * n)) (s : Fin 9) :
    s.castAdd n ∈ trimShortSources n D i ↔
      (finProdFinEquiv.symm i).1 = s ∧ (finProdFinEquiv.symm i).2.val < D := by
  have left : s.castAdd n = (finProdFinEquiv.symm i).1.castAdd n ↔ (finProdFinEquiv.symm i).1 = s :=
    ⟨fun eq => ((Fin.castAdd_injective _ _) eq).symm, fun eq => by rw [eq]⟩
  by_cases h : (finProdFinEquiv.symm i).2.val < D
  · simp only [trimShortSources, shortRows, h, ite_true, List.mem_cons, List.not_mem_nil, or_false,
      castAdd_ne_natAdd, left, and_true]
  · simp only [trimShortSources, h, ite_false, List.mem_singleton, castAdd_ne_natAdd, and_false]

private theorem trimShortSources_target_mem {n D : ℕ} (i : Fin (9 * n)) (t : Fin n) :
    t.natAdd 9 ∈ trimShortSources n D i ↔ (finProdFinEquiv.symm i).2 = t := by
  have right : t.natAdd 9 = (finProdFinEquiv.symm i).2.natAdd 9 ↔ (finProdFinEquiv.symm i).2 = t :=
    ⟨fun eq => ((Fin.natAdd_injective _ _) eq).symm, fun eq => by rw [eq]⟩
  have separate : t.natAdd 9 ≠ (finProdFinEquiv.symm i).1.castAdd n :=
    (castAdd_ne_natAdd _ _).symm
  by_cases h : (finProdFinEquiv.symm i).2.val < D
  · simp only [trimShortSources, shortRows, h, ite_true, List.mem_cons, List.not_mem_nil, or_false,
      separate, false_or, right]
  · simp only [trimShortSources, h, ite_false, List.mem_singleton, right]

private theorem trimShortSources_source_degree {n D : ℕ} (width : D ≤ n) (s : Fin 9) :
    (occurrences (fun i => (trimShortSources n D i).toFinset) (s.castAdd n)).card = D := by
  let map : Fin D ↪ Fin (9 * n) :=
    ⟨fun t => finProdFinEquiv (s, t.castLE width), fun a b same =>
      Fin.ext (congrArg (fun z : Fin 9 × Fin n => z.2.val)
        (finProdFinEquiv.injective same))⟩
  have mapApply (t : Fin D) : map t = finProdFinEquiv (s, t.castLE width) := rfl
  have support : occurrences (fun i => (trimShortSources n D i).toFinset) (s.castAdd n) =
      (univ : Finset (Fin D)).map map := by
    ext i
    simp only [mem_occurrences, List.mem_toFinset, trimShortSources_source_mem, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨source, inside⟩
      refine ⟨⟨(finProdFinEquiv.symm i).2.val,inside⟩, ?_⟩
      apply finProdFinEquiv.symm.injective
      rw [mapApply, Equiv.symm_apply_apply]
      exact Prod.ext source.symm (Fin.ext rfl)
    · rintro ⟨t, rfl⟩
      simp only [mapApply, Equiv.symm_apply_apply, true_and, Fin.val_castLE]
      exact t.isLt
  rw [support, card_map, card_univ, Fintype.card_fin]

private theorem trimShortSources_target_degree {n D : ℕ} (t : Fin n) :
    (occurrences (fun i => (trimShortSources n D i).toFinset) (t.natAdd 9)).card = 9 := by
  let map : Fin 9 ↪ Fin (9 * n) :=
    ⟨fun s => finProdFinEquiv (s,t), fun _ _ same => congrArg Prod.fst (finProdFinEquiv.injective same)⟩
  have mapApply (s : Fin 9) : map s = finProdFinEquiv (s, t) := rfl
  have support : occurrences (fun i => (trimShortSources n D i).toFinset) (t.natAdd 9) =
      (univ : Finset (Fin 9)).map map := by
    ext i
    simp only [mem_occurrences, List.mem_toFinset, trimShortSources_target_mem, mem_map, mem_univ, true_and]
    constructor
    · intro eq
      refine ⟨(finProdFinEquiv.symm i).1, ?_⟩
      apply finProdFinEquiv.symm.injective
      simp only [mapApply, Equiv.symm_apply_apply]
      exact Prod.ext rfl eq.symm
    · rintro ⟨s, rfl⟩
      simp only [mapApply, Equiv.symm_apply_apply]
  rw [support, card_map, card_univ, Fintype.card_fin]

private theorem padded_degree_left {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (x : Fin n) :
    (occurrences (fun i => (finSumListRows left right i).toFinset) (x.castAdd v)).card =
      (occurrences (fun i => (left i).toFinset) x).card := by
  let embed : Fin p ↪ Fin (p + q) := ⟨Fin.castAdd q, Fin.castAdd_injective _ _⟩
  have support : occurrences (fun i => (finSumListRows left right i).toFinset) (x.castAdd v) =
      (occurrences (fun i => (left i).toFinset) x).map embed := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [mem_occurrences, List.mem_toFinset, padded_left_row, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, on, eq⟩
        have same := Fin.castAdd_injective _ _ eq
        exact ⟨j, same ▸ on, rfl⟩
      · rintro ⟨k, on, eq⟩
        have same := Fin.castAdd_injective _ _ eq
        exact ⟨x, same ▸ on, rfl⟩
    · simp only [mem_occurrences, List.mem_toFinset, padded_right_row, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, _, eq⟩
        exact (castAdd_ne_natAdd x y eq.symm).elim
      · rintro ⟨k, _, eq⟩
        exact (castAdd_ne_natAdd k j eq).elim
  rw [support, card_map]

private theorem padded_degree_right {n p v q : ℕ} (left : Fin p → List (Fin n))
    (right : Fin q → List (Fin v)) (x : Fin v) :
    (occurrences (fun i => (finSumListRows left right i).toFinset) (x.natAdd n)).card =
      (occurrences (fun i => (right i).toFinset) x).card := by
  let embed : Fin q ↪ Fin (p + q) := ⟨Fin.natAdd p, Fin.natAdd_injective _ _⟩
  have support : occurrences (fun i => (finSumListRows left right i).toFinset) (x.natAdd n) =
      (occurrences (fun i => (right i).toFinset) x).map embed := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [mem_occurrences, List.mem_toFinset, padded_left_row, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, _, eq⟩
        exact (castAdd_ne_natAdd y x eq).elim
      · rintro ⟨k, _, eq⟩
        exact (castAdd_ne_natAdd j k eq.symm).elim
    · simp only [mem_occurrences, List.mem_toFinset, padded_right_row, List.mem_map, mem_map,
        embed, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, on, eq⟩
        have same := Fin.natAdd_injective _ _ eq
        exact ⟨j, same ▸ on, rfl⟩
      · rintro ⟨k, on, eq⟩
        have same := Fin.natAdd_injective _ _ eq
        exact ⟨x, same ▸ on, rfl⟩
  rw [support, card_map]


private abbrev unevenN := longSize + (9 + longSize)
private abbrev unevenP := longSize + 9 * longSize
private abbrev unevenM := 240 * longSize
private abbrev unevenD := 4 * unevenM / unevenN

private theorem unevenLongSize_large : 1736 ≤ longSize := by
  have group := uneven_long_group_large
  rw [Nat.card_eq_fintype_card] at group
  change 868 ≤ auditGroupCount 220 at group
  change 1736 ≤ auditGroupCount 220 + auditGroupCount 220
  omega

private theorem unevenWidth_nat : 4 * unevenM / unevenP = 96 := by
  have n := unevenLongSize_large
  apply (Nat.div_eq_iff (show 0 < unevenP by change 0 < longSize + 9 * longSize; omega)).mpr
  change 96 * (longSize + 9 * longSize) ≤ 4 * (240 * longSize) ∧
    4 * (240 * longSize) ≤ 96 * (longSize + 9 * longSize) + (longSize + 9 * longSize) - 1
  omega

private theorem unevenDegree_bounds : 96 ≤ unevenD ∧ unevenD ≤ 480 ∧ unevenD ≤ longSize := by
  have large := unevenLongSize_large
  have divPos : 0 < unevenN := by change 0 < longSize + (9 + longSize); omega
  have low : 96 ≤ unevenD := by
    apply (Nat.le_div_iff_mul_le divPos).mpr
    change 96 * (longSize + (9 + longSize)) ≤ 4 * (240 * longSize)
    omega
  have high : unevenD ≤ 480 := by
    have h : unevenD < 481 := by
      apply (Nat.div_lt_iff_lt_mul divPos).mpr
      change 4 * (240 * longSize) < 481 * (longSize + (9 + longSize))
      omega
    omega
  exact ⟨low, high, high.trans (by omega)⟩

private theorem unevenChargeVertex : (unevenM - 1) / (4 * unevenN) = 29 := by
  have large := unevenLongSize_large
  apply (Nat.div_eq_iff (by change 0 < 4 * (longSize + (9 + longSize)); omega)).mpr
  change 29 * (4 * (longSize + (9 + longSize))) ≤ 240 * longSize - 1 ∧
    240 * longSize - 1 ≤ 29 * (4 * (longSize + (9 + longSize))) +
      4 * (longSize + (9 + longSize)) - 1
  omega

private theorem unevenChargeRow : (unevenM - 1) / (4 * unevenP) = 5 := by
  have large := unevenLongSize_large
  apply (Nat.div_eq_iff (by change 0 < 4 * (longSize + 9 * longSize); omega)).mpr
  change 5 * (4 * (longSize + 9 * longSize)) ≤ 240 * longSize - 1 ∧
    240 * longSize - 1 ≤ 5 * (4 * (longSize + 9 * longSize)) +
      4 * (longSize + 9 * longSize) - 1
  omega

private abbrev unevenShortSource (s : Fin 9) : Fin unevenN := (s.castAdd longSize).natAdd longSize
private abbrev unevenShortTarget (t : Fin longSize) : Fin unevenN := (t.natAdd 9).natAdd longSize

private def unevenSourceEmbed : Fin 9 ↪ Fin unevenN :=
  ⟨unevenShortSource, fun _ _ eq => Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ eq)⟩

private def unevenShortEmbed : Fin (9 * longSize) ↪ Fin unevenP :=
  ⟨Fin.natAdd longSize, Fin.natAdd_injective _ _⟩

private def unevenLongEmbed : Fin longSize ↪ Fin unevenP :=
  ⟨Fin.castAdd (9 * longSize), Fin.castAdd_injective _ _⟩

private def unevenCutA : Finset (Fin unevenN) := ((univ : Finset (Fin 9)).map unevenSourceEmbed)ᶜ
private def unevenCutB : Finset (Fin unevenP) := univ.map unevenShortEmbed

private theorem unevenCutA_omits (v : Fin unevenN) :
    v ∉ unevenCutA ↔ ∃ s : Fin 9, unevenShortSource s = v := by
  change v ∉ ((univ : Finset (Fin 9)).map unevenSourceEmbed)ᶜ ↔ _
  simp only [mem_compl, not_not, mem_map, mem_univ, true_and]
  rfl

private theorem unevenCutA_source (s : Fin 9) : unevenShortSource s ∉ unevenCutA :=
  (unevenCutA_omits _).mpr ⟨s, rfl⟩

private theorem unevenCutA_target (t : Fin longSize) : unevenShortTarget t ∈ unevenCutA := by
  by_contra outside
  obtain ⟨s, same⟩ := (unevenCutA_omits _).mp outside
  exact castAdd_ne_natAdd s t (Fin.natAdd_injective _ _ same)

private theorem unevenCutB_omits :
    unevenCutBᶜ = (univ : Finset (Fin longSize)).map unevenLongEmbed := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change j.castAdd (9 * longSize) ∈ (univ.map unevenShortEmbed)ᶜ ↔
      j.castAdd (9 * longSize) ∈ univ.map unevenLongEmbed
    simp only [mem_compl, mem_map, mem_univ, true_and]
    have on : ∃ k, unevenLongEmbed k = j.castAdd (9 * longSize) := ⟨j,rfl⟩
    exact ⟨fun _ => on, fun _ ⟨k,same⟩ => castAdd_ne_natAdd j k same.symm⟩
  · change j.natAdd longSize ∈ (univ.map unevenShortEmbed)ᶜ ↔
      j.natAdd longSize ∈ univ.map unevenLongEmbed
    simp only [mem_compl, mem_map, mem_univ, true_and]
    have on : ∃ k, unevenShortEmbed k = j.natAdd longSize := ⟨j,rfl⟩
    exact ⟨fun h => (h on).elim, fun ⟨k,same⟩ _ => castAdd_ne_natAdd k j same⟩

private theorem unevenCutB_omits_iff (i : Fin unevenP) :
    i ∉ unevenCutB ↔ ∃ j : Fin longSize, j.castAdd (9 * longSize) = i := by
  rw [← mem_compl, unevenCutB_omits]
  simp only [mem_map, mem_univ, true_and]
  rfl

private theorem unevenCutA_card : unevenCutA.card = 2 * longSize := by
  unfold unevenCutA
  rw [card_compl, card_map]
  simp only [card_univ, Fintype.card_fin]
  change longSize + (9 + longSize) - 9 = 2 * longSize
  omega

private theorem unevenCutA_omitted_card : unevenCutAᶜ.card = 9 := by
  unfold unevenCutA
  simp only [compl_compl, card_map, card_univ, Fintype.card_fin]

private theorem unevenCutB_omitted_card : unevenCutBᶜ.card = longSize := by
  simp only [unevenCutB_omits, card_map, card_univ, Fintype.card_fin]

private theorem unevenShort_original (i : Fin (9 * longSize)) :
    unevenRows (i.natAdd longSize) =
      [unevenShortSource (finProdFinEquiv.symm i).1, unevenShortTarget (finProdFinEquiv.symm i).2] := by
  rw [unevenRows, padded_right_row]
  rfl

private theorem unevenCut_rectangle :
    (∑ i ∈ unevenCutB, ((unevenRows i).toFinset ∩ unevenCutA).card) = 9 * longSize := by
  unfold unevenCutB
  rw [sum_map]
  calc
    _ = ∑ _ : Fin (9 * longSize), (1 : ℕ) := by
      apply sum_congr rfl
      intro i _
      change ((unevenRows (i.natAdd longSize)).toFinset ∩ unevenCutA).card = 1
      rw [unevenShort_original]
      have points :
          ([unevenShortSource (finProdFinEquiv.symm i).1,
            unevenShortTarget (finProdFinEquiv.symm i).2].toFinset ∩ unevenCutA) =
            {unevenShortTarget (finProdFinEquiv.symm i).2} := by
        ext x
        simp only [mem_inter, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, mem_singleton]
        constructor
        · rintro ⟨rfl | same, inside⟩
          · exact (unevenCutA_source _ inside).elim
          · exact same
        · rintro rfl
          exact ⟨Or.inr rfl, unevenCutA_target _⟩
      rw [points, card_singleton]
    _ = _ := by simp

private def unevenCutKept : Fin unevenP → List (Fin unevenN) :=
  finSumListRows (auditPrefixRows 220 96) (trimShortSources longSize unevenD)

private theorem unevenCutKept_sublist (i : Fin unevenP) : (unevenCutKept i).Sublist (unevenRows i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [unevenCutKept, unevenRows, padded_left_row, padded_left_row]
    exact (auditPrefixRows_sublist 220 (by decide) j).map _
  · rw [unevenCutKept, unevenRows, padded_right_row, padded_right_row]
    exact (trimShortSources_sublist _ _ j).map _

private theorem unevenCutKept_length (i : Fin unevenP) : (unevenCutKept i).length ≤ 96 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [unevenCutKept, padded_left_row, List.length_map]
    exact (List.length_ofFn).le
  · have bound := (unevenCutKept_sublist (j.natAdd longSize)).length_le
    rw [unevenShort_original, List.length_cons, List.length_cons, List.length_nil] at bound
    exact bound.trans (by decide)

private theorem unevenCutKept_degree (v : Fin unevenN) :
    (occurrences (fun i => (unevenCutKept i).toFinset) v).card ≤ unevenD := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) v
  · rw [unevenCutKept, padded_degree_left, auditPrefixRows_degree 220 (by decide)]
    exact unevenDegree_bounds.1
  · rw [unevenCutKept, padded_degree_right]
    refine Fin.addCases (fun s => ?_) (fun t => ?_) j
    · rw [trimShortSources_source_degree unevenDegree_bounds.2.2]
    · rw [trimShortSources_target_degree]
      exact (by decide : 9 ≤ 96).trans unevenDegree_bounds.1

private theorem unevenCut_saturated :
    IncidenceCutSaturation unevenRows unevenCutKept 96 unevenD unevenCutA unevenCutB := by
  constructor
  · intro i inB v inA present
    obtain ⟨j, _, rfl⟩ := mem_map.mp (show i ∈ univ.map unevenShortEmbed from inB)
    change v ∈ unevenRows (j.natAdd longSize) at present
    rw [unevenShort_original, List.mem_cons, List.mem_singleton] at present
    rcases present with rfl | rfl
    · exact (unevenCutA_source _ inA).elim
    · change _ ∈ unevenCutKept (j.natAdd longSize)
      rw [unevenCutKept, padded_right_row]
      apply List.mem_map_of_mem
      exact (trimShortSources_target_mem j _).mpr rfl
  · intro i outside
    obtain ⟨j,rfl⟩ := (unevenCutB_omits_iff i).mp outside
    rw [unevenCutKept, padded_left_row, List.length_map]
    exact List.length_ofFn
  · intro v outside
    obtain ⟨s,rfl⟩ := (unevenCutA_omits v).mp outside
    change (occurrences (fun i => (unevenCutKept i).toFinset)
      ((s.castAdd longSize).natAdd longSize)).card = unevenD
    rw [unevenCutKept, padded_degree_right, trimShortSources_source_degree unevenDegree_bounds.2.2]
  · intro i outsideRow v outsideLabel present
    obtain ⟨j,rfl⟩ := (unevenCutB_omits_iff i).mp outsideRow
    obtain ⟨s,rfl⟩ := (unevenCutA_omits v).mp outsideLabel
    rw [unevenCutKept, padded_left_row] at present
    obtain ⟨x,_,same⟩ := List.mem_map.mp present
    exact castAdd_ne_natAdd x (s.castAdd longSize) same


private theorem unevenCut_capacity :
    incidenceSubrowCutCapacity unevenRows 96 unevenD unevenCutA unevenCutB =
      105 * longSize + 9 * unevenD := by
  unfold incidenceSubrowCutCapacity
  rw [unevenCutA_omitted_card, unevenCutB_omitted_card, unevenCut_rectangle]
  ring

private theorem unevenCut_mass : (∑ i, (unevenCutKept i).length) = 105 * longSize + 9 * unevenD :=
  (unevenCut_saturated.mass_eq_capacity (fun i => (unevenRows_full.2.1 i).2)
    unevenCutKept_sublist).trans unevenCut_capacity

private theorem unevenCut_minimizes (A : Finset (Fin unevenN)) (B : Finset (Fin unevenP)) :
    incidenceSubrowCutCapacity unevenRows 96 unevenD unevenCutA unevenCutB ≤
      incidenceSubrowCutCapacity unevenRows 96 unevenD A B := by
  rw [unevenCut_capacity]
  exact (exists_capped_subrows_iff_incidence_cuts unevenRows (fun i => (unevenRows_full.2.1 i).2)
    96 unevenD (105 * longSize + 9 * unevenD)).mp
    ⟨unevenCutKept, unevenCutKept_sublist, unevenCutKept_length, unevenCutKept_degree, unevenCut_mass⟩ A B

private theorem unevenCut_global_margin_fails : ¬ frozenIncidenceCutMargin unevenN unevenP unevenM unevenRows := by
  intro margin
  have necessary := margin unevenCutA unevenCutB
  simp only [Fintype.card_fin] at necessary
  change (unevenM - 1) / (4 * unevenN) * unevenN + (unevenM - 1) / (4 * unevenP) * unevenP <
    incidenceSubrowCutCapacity unevenRows (4 * unevenM / unevenP) unevenD unevenCutA unevenCutB at necessary
  rw [unevenChargeVertex, unevenChargeRow, unevenWidth_nat, unevenCut_capacity] at necessary
  have high := unevenDegree_bounds.2.1
  have large := unevenLongSize_large
  change 29 * (longSize + (9 + longSize)) + 5 * (longSize + 9 * longSize) <
    105 * longSize + 9 * unevenD at necessary
  omega

private theorem unevenCut_omitted_row_margin :
    (unevenM - 1) / (4 * unevenN) * unevenCutA.card +
      (unevenM - 1) / (4 * unevenP) * unevenCutBᶜ.card <
    96 * unevenCutBᶜ.card := by
  rw [unevenChargeVertex, unevenChargeRow, unevenCutA_card, unevenCutB_omitted_card]
  have large := unevenLongSize_large
  omega

/-- The uneven dense full-five-free system has an exact whole-support
clipping optimum below the global peeling threshold. Its minimizing cut
has a positive margin on the long-row side, using the original caps. -/
theorem half_five_dense_minimum_cut_certifies_local_margin :
    ∃ N : ℕ, 1736 ≤ N ∧
      let n := N + (9 + N)
      let p := N + 9 * N
      let M := 240 * N
      let D := 4 * M / n
      ∃ rows : Fin p → List (Fin n),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
        BridgeFree (Before rows) 5 ∧ (∑ i, (rows i).length) = M ∧
        8 * n ≤ M ∧ 8 * p ≤ M ∧ 4 * M / p = 96 ∧
        ¬ frozenIncidenceCutMargin n p M rows ∧
        ∃ (A : Finset (Fin n)) (B : Finset (Fin p)) (kept : Fin p → List (Fin n)),
          A.card = 2 * N ∧ Aᶜ.card = 9 ∧ Bᶜ.card = N ∧
          (∀ i, (kept i).Sublist (rows i)) ∧ (∀ i, (kept i).length ≤ 96) ∧
          (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ D) ∧
          IncidenceCutSaturation rows kept 96 D A B ∧
          (∑ i, (kept i).length) = 105 * N + 9 * D ∧
          incidenceSubrowCutCapacity rows 96 D A B = 105 * N + 9 * D ∧
          (∀ A' B', incidenceSubrowCutCapacity rows 96 D A B ≤
            incidenceSubrowCutCapacity rows 96 D A' B') ∧
          ((M - 1) / (4 * n)) * A.card + ((M - 1) / (4 * p)) * Bᶜ.card < 96 * Bᶜ.card := by
  have large := unevenLongSize_large
  obtain ⟨distinct, well, free, mass⟩ := unevenRows_full
  have dense : 8 * unevenN ≤ unevenM := by
    change 8 * (longSize + (9 + longSize)) ≤ 240 * longSize
    omega
  have long : 8 * unevenP ≤ unevenM := by
    change 8 * (longSize + 9 * longSize) ≤ 240 * longSize
    omega
  exact ⟨longSize, large, unevenRows, distinct, well, free, mass, dense, long, unevenWidth_nat,
    unevenCut_global_margin_fails, unevenCutA, unevenCutB, unevenCutKept, unevenCutA_card,
    unevenCutA_omitted_card, unevenCutB_omitted_card, unevenCutKept_sublist, unevenCutKept_length,
    unevenCutKept_degree, unevenCut_saturated, unevenCut_mass, unevenCut_capacity, unevenCut_minimizes,
    unevenCut_omitted_row_margin⟩

end

end OnlineReachabilityPreservers
