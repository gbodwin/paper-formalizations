import OnlineReachabilityPreservers.BridgeAtJoint
import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit
import OnlineReachabilityPreservers.HalfSixResidualTerminalPairs

/-! The residual pair graph may be a clique even with unique intersections
and half-bridge exclusion at every cutoff. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- Each group has a transitive triangle ending at its common label and a
three-cycle through it. A row serves both roles within its own group. -/
private def joinedTerminalBase : Fin 5 → List (Fin 5) :=
  ![[1,0],[4,0],[1,2],[2,0,3],[3,4]]

local instance joinedTerminalDecidableBefore {I V : Type*} [DecidableEq V] (rows : I → List V) (i : I) (x y : V) :
    Decidable (BeforeIn rows i x y) := by unfold BeforeIn; infer_instance

set_option maxRecDepth 12000 in
private theorem joinedTerminalBase_halfFree (k : ℕ) : HalfBridgeFree (BeforeIn joinedTerminalBase) k :=
  halfFree_of_no_earlier_last_rainbow_prefix joinedTerminalBase (by decide +kernel) k

private abbrev JoinedTerminalRow (t : ℕ) := Fin 2 ×ₗ (Fin t ×ₗ Fin 5)

private def phase (r : Fin 5) : Fin 2 := if r < 2 then 0 else 1

private def joinedSide {t : ℕ} (i : JoinedTerminalRow t) : Fin t := (ofLex (ofLex i).2).1
private def joinedRole {t : ℕ} (i : JoinedTerminalRow t) : Fin 5 := (ofLex (ofLex i).2).2

private def joinedRow {t : ℕ} (j : Fin t) (r : Fin 5) : JoinedTerminalRow t :=
  toLex (phase r, toLex (j,r))
private abbrev JoinedTerminalVertex (t : ℕ) := WithBot (Fin t ×ₗ Fin 4)

local instance joinedTerminalVertexFintype {t : ℕ} : Fintype (JoinedTerminalVertex t) :=
  inferInstanceAs (Fintype (Option (Fin t ×ₗ Fin 4)))

local instance joinedTerminalVertexDecidableEq {t : ℕ} : DecidableEq (JoinedTerminalVertex t) :=
  inferInstanceAs (DecidableEq (Option (Fin t ×ₗ Fin 4)))

private def joinedTerminalLabel {t : ℕ} (side : Fin t) : Fin 5 → JoinedTerminalVertex t :=
  Fin.cases none (fun v => some (toLex (side,v)))

private def joinedTerminalForget {t : ℕ} : JoinedTerminalVertex t → Fin 5 :=
  fun v => v.elim 0 (fun x => (ofLex x).2.succ)

private theorem joinedTerminal_forget_label {t : ℕ} (side : Fin t) (v : Fin 5) :
    joinedTerminalForget (joinedTerminalLabel side v) = v := by
  refine Fin.cases ?_ (fun w => ?_) v <;> rfl

/-- Many groups share their central label, with incoming cycle rows and
river rows arriving before all the rows that serve both late roles. -/
private def joinedTerminalRows {t : ℕ} (i : JoinedTerminalRow t) : List (JoinedTerminalVertex t) :=
  if (ofLex i).1 = phase (joinedRole i) then
    (joinedTerminalBase (joinedRole i)).map (joinedTerminalLabel (joinedSide i))
  else []

private theorem joinedTerminal_overlap {t : ℕ} {i j : JoinedTerminalRow t} {x : JoinedTerminalVertex t}
    (different : joinedSide i ≠ joinedSide j) (a : x ∈ joinedTerminalRows i)
    (b : x ∈ joinedTerminalRows j) : x = none := by
  unfold joinedTerminalRows at a b
  split at a <;> split at b <;> try contradiction
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp a
  obtain ⟨v, _, same⟩ := List.mem_map.mp b
  cases u using Fin.cases with
  | zero => rfl
  | succ u =>
    cases v using Fin.cases with
    | zero => cases same
    | succ v =>
      have equal := Option.some.inj same
      exact (different (congrArg (fun z => (ofLex z).1) equal).symm).elim

private theorem joinedTerminal_rows_simple {t : ℕ} (i : JoinedTerminalRow t) :
    (joinedTerminalRows i).Nodup := by
  unfold joinedTerminalRows
  split
  · exact (by decide +kernel : ∀ a : Fin 5, (joinedTerminalBase a).Nodup) (joinedRole i) |>.map
      (fun _ _ eq => (joinedTerminal_forget_label _ _).symm.trans
        ((congrArg joinedTerminalForget eq).trans (joinedTerminal_forget_label _ _)))
  · exact List.nodup_nil

private theorem joinedTerminal_steps {t : ℕ} (i : JoinedTerminalRow t) {x y : JoinedTerminalVertex t}
    (h : BeforeIn joinedTerminalRows i x y) :
    BeforeIn joinedTerminalBase (joinedRole i) (joinedTerminalForget x) (joinedTerminalForget y) := by
  have active : (ofLex i).1 = phase (joinedRole i) := by
    by_contra inactive
    have on := h.1
    simp [joinedTerminalRows,inactive] at on
  have projection : (joinedTerminalRows i).map joinedTerminalForget = joinedTerminalBase (joinedRole i) := by
    simp [joinedTerminalRows, active, List.map_map, Function.comp_def, joinedTerminal_forget_label]
  have simple : ((joinedTerminalRows i).map joinedTerminalForget).Nodup :=
    projection.symm ▸ (by decide +kernel : ∀ a : Fin 5, (joinedTerminalBase a).Nodup) (joinedRole i)
  simpa only [BeforeIn,projection] using listBefore_map joinedTerminalForget simple h

private theorem joinedTerminal_mem {t : ℕ} {i : JoinedTerminalRow t} {x : JoinedTerminalVertex t}
    (h : x ∈ joinedTerminalRows i) : joinedTerminalLabel (joinedSide i) (joinedTerminalForget x) = x := by
  unfold joinedTerminalRows at h
  split at h <;> try contradiction
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  rw [joinedTerminal_forget_label]

private theorem joinedTerminal_active {t : ℕ} {i : JoinedTerminalRow t} {x : JoinedTerminalVertex t}
    (h : x ∈ joinedTerminalRows i) : joinedRow (joinedSide i) (joinedRole i) = i := by
  by_cases active : (ofLex i).1 = phase (joinedRole i)
  · apply ofLex.injective
    exact Prod.ext active.symm (toLex_ofLex _)
  · simp [joinedTerminalRows,active] at h

private theorem joinedRole_of_earlier {t : ℕ} {i j : JoinedTerminalRow t} {x y : JoinedTerminalVertex t}
    (a : x ∈ joinedTerminalRows i) (b : y ∈ joinedTerminalRows j)
    (same : joinedSide i = joinedSide j) (early : i < j) : joinedRole i < joinedRole j := by
  rw [← joinedTerminal_active a, ← joinedTerminal_active b] at early
  change toLex (phase (joinedRole i), toLex (joinedSide i,joinedRole i)) <
    toLex (phase (joinedRole j), toLex (joinedSide j,joinedRole j)) at early
  rcases Prod.Lex.toLex_lt_toLex.mp early with first | ⟨_,second⟩
  · by_cases left : joinedRole i < 2 <;> by_cases right : joinedRole j < 2 <;>
      simp [phase,left,right] at first
    exact left.trans_le (le_of_not_gt right)
  · rcases Prod.Lex.toLex_lt_toLex.mp second with apart | ⟨_,last⟩
    · exact (apart.ne same).elim
    · exact last

private theorem joinedTerminal_halfFree {t : ℕ} (k : ℕ) :
    HalfBridgeFree (BeforeIn (@joinedTerminalRows t)) k := by
  intro d hk b early
  let label := @joinedSide t
  have own (a : Fin (d+1)) : label (b.arc a) = label b.river :=
    b.arc_label_eq_of_single_shared_vertex label none
      (fun {_ _ _} => joinedTerminal_overlap) a
  have sameSide {i j : JoinedTerminalRow t} {x y : JoinedTerminalVertex t}
      (a : x ∈ joinedTerminalRows i) (b : y ∈ joinedTerminalRows j)
      (equal : joinedRole i = joinedRole j) (side : label i = label j) : i = j :=
    (joinedTerminal_active a).symm.trans (congrArg₂ joinedRow side equal |>.trans (joinedTerminal_active b))
  have vertexProject (j : Fin (d+2)) :
      joinedTerminalLabel (label b.river) (joinedTerminalForget (b.vertex j)) = b.vertex j := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨a,rfl⟩ | rfl
    · rw [← own a]
      exact joinedTerminal_mem (b.arcStep a).1
    · exact joinedTerminal_mem b.riverStep.2.1
  let small : Bridge (BeforeIn joinedTerminalBase) d :=
    ⟨joinedTerminalForget ∘ b.vertex, (fun j => joinedRole (b.arc j)), joinedRole b.river,
      (fun i j eq => b.distinctVertices ((vertexProject i).symm.trans
        ((congrArg (joinedTerminalLabel (label b.river)) eq).trans (vertexProject j)))),
      (fun i j eq => b.distinctArcs (sameSide (b.arcStep i).1 (b.arcStep j).1 eq ((own i).trans (own j).symm))),
      (fun i eq => b.river_ne_arc i (sameSide b.riverStep.1 (b.arcStep i).1 eq (own i).symm)),
      joinedTerminal_steps _ b.riverStep,
      (fun i => joinedTerminal_steps _ (b.arcStep i))⟩
  apply joinedTerminalBase_halfFree k hk small
  exact joinedRole_of_earlier (b.arcStep (Fin.last d)).1 b.riverStep.1 (own (Fin.last d)) early


private theorem joinedRow_injective {t : ℕ} {i j : Fin t} {a b : Fin 5}
    (equal : joinedRow i a = joinedRow j b) : i = j ∧ a = b :=
  ⟨congrArg joinedSide equal, congrArg joinedRole equal⟩

private theorem joinedRow_earlier {t : ℕ} {i j : Fin t} {a b : Fin 5} (same : phase a = phase b)
    (early : i < j) : joinedRow i a < joinedRow j b :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨same, Prod.Lex.toLex_lt_toLex.mpr (Or.inl early)⟩)

private theorem joinedTerminal_atRow {t : ℕ} (i : Fin t) (role : Fin 5) :
    joinedTerminalRows (joinedRow i role) = (joinedTerminalBase role).map (joinedTerminalLabel i) := by
  simp [joinedTerminalRows, joinedRole, joinedSide, joinedRow]

private theorem joinedRoot_incident {t : ℕ} {r : JoinedTerminalRow t} :
    (none : JoinedTerminalVertex t) ∈ joinedTerminalRows r ↔
      ∃ i : Fin t, r = joinedRow i 0 ∨ r = joinedRow i 1 ∨ r = joinedRow i 3 := by
  have core : ∀ a : Fin 5, 0 ∈ joinedTerminalBase a ↔ a = 0 ∨ a = 1 ∨ a = 3 := by decide +kernel
  constructor
  · intro on
    have active := joinedTerminal_active on
    rw [← active, joinedTerminal_atRow] at on
    obtain ⟨v, on, equal⟩ := List.mem_map.mp on
    have zero : v = 0 := by
      have h := congrArg joinedTerminalForget equal
      rwa [joinedTerminal_forget_label] at h
    refine ⟨joinedSide r, ?_⟩
    rcases (core _).mp (zero ▸ on) with first | second | third
    · exact Or.inl (active.symm.trans (congrArg _ first))
    · exact Or.inr (Or.inl (active.symm.trans (congrArg _ second)))
    · exact Or.inr (Or.inr (active.symm.trans (congrArg _ third)))
  · rintro ⟨i, h | h | h⟩ <;> rw [h, joinedTerminal_atRow] <;>
      exact List.mem_map.mpr ⟨0, by decide +kernel, rfl⟩

private def beforeJoinedRoot {t : ℕ} : Finset (JoinedTerminalRow t) :=
  univ.map ⟨fun j : Fin t × Fin 2 => joinedRow j.1 (Fin.castLE (by decide) j.2),
    fun _ _ eq => Prod.ext (joinedRow_injective eq).1
      (Fin.ext (congrArg (fun i : Fin 5 => i.val) (joinedRow_injective eq).2))⟩

private theorem mem_beforeJoinedRoot {t : ℕ} {i : JoinedTerminalRow t} :
    i ∈ beforeJoinedRoot ↔ ∃ j : Fin t, i = joinedRow j 0 ∨ i = joinedRow j 1 := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_map.mp h
    fin_cases k
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j,h | h⟩
    · exact mem_map.mpr ⟨(j,0),mem_univ _,h.symm⟩
    · exact mem_map.mpr ⟨(j,1),mem_univ _,h.symm⟩

private theorem beforeJoinedRoot_card {t : ℕ} : (@beforeJoinedRoot t).card = 2*t := by
  simp [beforeJoinedRoot, Fintype.card_prod, Nat.mul_comm]

private theorem beforeJoinedRoot_precedes {t : ℕ} {r : JoinedTerminalRow t} (i : Fin t)
    (early : r ∈ beforeJoinedRoot) : r < joinedRow i 3 := by
  rcases mem_beforeJoinedRoot.mp early with ⟨j, rfl | rfl⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide : phase 0 < phase 3))
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide : phase 1 < phase 3))

private theorem joinedRoot_late_rank {t : ℕ} (i : Fin t) :
    degreeOccurrenceRank joinedTerminalRows (joinedRow i 3) none = 2*t + i.val := by
  let embedding : Fin t ↪ JoinedTerminalRow t :=
    ⟨fun j => joinedRow j 3, fun _ _ eq => (joinedRow_injective eq).1⟩
  let late := (Iio i).map embedding
  have ordered {j : Fin t} : joinedRow j 3 < joinedRow i 3 ↔ j < i := by
    refine ⟨?_, joinedRow_earlier rfl⟩
    intro lt
    rcases Prod.Lex.toLex_lt_toLex.mp lt with impossible | ⟨_,middle⟩
    · exact (lt_irrefl _ impossible).elim
    · rcases Prod.Lex.toLex_lt_toLex.mp middle with strict | ⟨_,impossible⟩
      · exact strict
      · exact (lt_irrefl _ impossible).elim
  have splitRank : predecessors (occurrences (fun r : JoinedTerminalRow t =>
      (joinedTerminalRows r).toFinset) none) (joinedRow i 3) = beforeJoinedRoot ∪ late := by
    ext row
    simp only [predecessors, occurrences,mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨on,earlier⟩
      rcases joinedRoot_incident.mp (List.mem_toFinset.mp on) with ⟨j, rfl | rfl | rfl⟩
      · exact Or.inl (mem_beforeJoinedRoot.mpr ⟨j,Or.inl rfl⟩)
      · exact Or.inl (mem_beforeJoinedRoot.mpr ⟨j,Or.inr rfl⟩)
      · exact Or.inr (mem_map.mpr ⟨j,mem_Iio.mpr (ordered.mp earlier),rfl⟩)
    · rintro (early | later)
      · obtain ⟨j,h⟩ := mem_beforeJoinedRoot.mp early
        exact ⟨List.mem_toFinset.mpr (joinedRoot_incident.mpr ⟨j,h.elim Or.inl (fun b => Or.inr (Or.inl b))⟩),
          beforeJoinedRoot_precedes i early⟩
      · obtain ⟨j,small,rfl⟩ := mem_map.mp later
        exact ⟨List.mem_toFinset.mpr (joinedRoot_incident.mpr ⟨j,Or.inr (Or.inr rfl)⟩), ordered.mpr (mem_Iio.mp small)⟩
  have disj : Disjoint (beforeJoinedRoot : Finset (JoinedTerminalRow t)) late := by
    apply disjoint_left.mpr
    intro x early first
    obtain ⟨i,_,rfl⟩ := mem_map.mp first
    rcases mem_beforeJoinedRoot.mp early with ⟨j,h | h⟩
    · exact (by decide : (3 : Fin 5) ≠ 0) (joinedRow_injective h).2
    · exact (by decide : (3 : Fin 5) ≠ 1) (joinedRow_injective h).2
  change (predecessors _ _).card = _
  erw [splitRank]
  rw [card_union_of_disjoint disj,beforeJoinedRoot_card,card_map,Fin.card_Iio]

private theorem joinedRoot_early_block {t : ℕ} (i : Fin t) {a : Fin 5} (first : a = 0 ∨ a = 1) :
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i a) none = 0 := by
  let prev := predecessors (occurrences (fun r : JoinedTerminalRow t =>
    (joinedTerminalRows r).toFinset) none) (joinedRow i a)
  have smaller : prev ⊆ beforeJoinedRoot := by
    intro row on
    simp only [prev, predecessors, occurrences, mem_filter, mem_univ, true_and] at on
    rcases joinedRoot_incident.mp (List.mem_toFinset.mp on.1) with ⟨j,rfl | rfl | rfl⟩
    · exact mem_beforeJoinedRoot.mpr ⟨j,Or.inl rfl⟩
    · exact mem_beforeJoinedRoot.mpr ⟨j,Or.inr rfl⟩
    · exact ((beforeJoinedRoot_precedes j (mem_beforeJoinedRoot.mpr ⟨i,first.elim
        (fun a => Or.inl (congrArg (joinedRow i) a)) (fun a => Or.inr (congrArg (joinedRow i) a))⟩)).not_gt on.2).elim
  have missing : joinedRow i a ∉ prev := by
    simp [prev,predecessors]
  have belongs : joinedRow i a ∈ beforeJoinedRoot :=
    mem_beforeJoinedRoot.mpr ⟨i,first.elim (fun a => Or.inl (congrArg (joinedRow i) a))
      (fun a => Or.inr (congrArg (joinedRow i) a))⟩
  have strict : prev.card < (2*t) := by
    rw [← beforeJoinedRoot_card (t := t)]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨smaller, fun eq => missing (eq.symm ▸ belongs)⟩)
  exact Nat.div_eq_of_lt strict

private theorem joinedRoot_late_block {t : ℕ} (i : Fin t) :
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 3) none = 1 := by
  have pos : 0 < 2*t := by have := i.isLt; omega
  change degreeOccurrenceRank joinedTerminalRows (joinedRow i 3) none / (2*t) = _
  rw [joinedRoot_late_rank, Nat.add_comm, Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_self pos,
    Nat.div_eq_of_lt (show i.val < 2*t by have := i.isLt; omega), Nat.add_zero]

private theorem joinedPrivate_block {t : ℕ} (large : 3 ≤ t) (j : Fin t) (x : Fin 4)
    (r : JoinedTerminalRow t) :
    listVertexBlockRank joinedTerminalRows (2*t) r (some (toLex (j,x))) = 0 := by
  let supports := (univ : Finset (Fin 5)).image (joinedRow j)
  have covers : predecessors (occurrences (fun r : JoinedTerminalRow t =>
      (joinedTerminalRows r).toFinset) (some (toLex (j,x)))) r ⊆ supports := by
    intro i on
    simp only [predecessors, occurrences, mem_filter, mem_univ,true_and] at on
    have mem := List.mem_toFinset.mp on.1
    have active := joinedTerminal_active mem
    have identity := joinedTerminal_mem mem
    change some (toLex (joinedSide i,x)) = some (toLex (j,x)) at identity
    have side := congrArg (fun z => (ofLex z).1) (Option.some.inj identity)
    exact mem_image.mpr ⟨joinedRole i,mem_univ _, (congrArg (fun j => joinedRow j (joinedRole i)) side).symm.trans active⟩
  have card5 : supports.card = 5 := by
    rw [card_image_of_injective _ (fun _ _ eq => (joinedRow_injective eq).2)]
    simp
  have bound := card_le_card covers
  rw [card5] at bound
  have small : (predecessors (occurrences (fun r : JoinedTerminalRow t =>
      (joinedTerminalRows r).toFinset) (some (toLex (j,x)))) r).card < 2*t :=
    bound.trans_lt (by omega)
  exact Nat.div_eq_of_lt small


private theorem joinedTerminal_unique {t : ℕ} {i j : JoinedTerminalRow t} {x y : JoinedTerminalVertex t}
    (different : i ≠ j) (xi : x ∈ joinedTerminalRows i) (xj : x ∈ joinedTerminalRows j)
    (yi : y ∈ joinedTerminalRows i) (yj : y ∈ joinedTerminalRows j) : x = y := by
  by_cases side : joinedSide i = joinedSide j
  · have roles : joinedRole i ≠ joinedRole j := fun eq =>
      different ((joinedTerminal_active xi).symm.trans
        ((congrArg₂ joinedRow side eq).trans (joinedTerminal_active xj)))
    let a := joinedRole i
    let b := joinedRole j
    have base (a b x y : Fin 5) (ab : a ≠ b)
        (xa : x ∈ joinedTerminalBase a) (xb : x ∈ joinedTerminalBase b)
        (ya : y ∈ joinedTerminalBase a) (yb : y ∈ joinedTerminalBase b) : x = y := by
      have count : ∀ a b : Fin 5, a ≠ b →
          ((joinedTerminalBase a).toFinset ∩ (joinedTerminalBase b).toFinset).card ≤ 1 := by decide +kernel
      exact card_le_one_iff.mp (count a b ab)
        (mem_inter.mpr ⟨List.mem_toFinset.mpr xa,List.mem_toFinset.mpr xb⟩)
        (mem_inter.mpr ⟨List.mem_toFinset.mpr ya,List.mem_toFinset.mpr yb⟩)
    have original {r : JoinedTerminalRow t} {z : JoinedTerminalVertex t} (on : z ∈ joinedTerminalRows r) :
        joinedTerminalForget z ∈ joinedTerminalBase (joinedRole r) := by
      rw [← joinedTerminal_active on,joinedTerminal_atRow] at on
      obtain ⟨u,on,eq⟩ := List.mem_map.mp on
      exact ((congrArg joinedTerminalForget eq).symm.trans (joinedTerminal_forget_label _ _)) ▸ on
    exact (joinedTerminal_mem xi).symm.trans
      ((congrArg (joinedTerminalLabel (joinedSide i)) (base a b _ _ roles
        (original xi) (original xj) (original yi) (original yj))).trans (joinedTerminal_mem yi))
  · exact (joinedTerminal_overlap side xi xj).trans (joinedTerminal_overlap side yi yj).symm

private theorem joinedTerminalStep {t : ℕ} (i : Fin t) {role x y : Fin 5}
    (h : BeforeIn joinedTerminalBase role x y) :
    BeforeIn joinedTerminalRows (joinedRow i role) (joinedTerminalLabel i x) (joinedTerminalLabel i y) := by
  have simple := joinedTerminal_rows_simple (joinedRow i role)
  rw [joinedTerminal_atRow] at simple
  simpa only [BeforeIn, joinedTerminal_atRow] using listBefore_map (joinedTerminalLabel i) simple h

private def joinedTerminalPattern {t : ℕ} {i j : Fin t} (early : i < j) :
    HalfSixTerminalPattern (@joinedTerminalRows t) none where
  triangle := threeListBridge
    (fun h => (by decide : (2 : Fin 5) ≠ 3) (joinedRow_injective h).2)
    (fun h => (by decide : (0 : Fin 5) ≠ 2) (joinedRow_injective h).2)
    (fun h => (by decide : (0 : Fin 5) ≠ 3) (joinedRow_injective h).2)
    (joinedTerminalStep j (by decide : BeforeIn joinedTerminalBase 2 1 2))
    (joinedTerminalStep j (by decide : BeforeIn joinedTerminalBase 3 2 0))
    (joinedTerminalStep j (by decide : BeforeIn joinedTerminalBase 0 1 0))
  terminal := rfl
  cycle := ![joinedRow i 3, joinedRow i 4, joinedRow i 1]
  distinctCycleRows := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> first | rfl | exact (by simpa using (joinedRow_injective eq).2)
  river_ne_cycle := by
    intro b eq
    fin_cases b <;> exact early.ne (congrArg joinedSide eq).symm
  arc_ne_cycle := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> exact early.ne (congrArg joinedSide eq).symm
  firstCorner := joinedTerminalLabel i 3
  secondCorner := joinedTerminalLabel i 4
  outStep := joinedTerminalStep i (by decide : BeforeIn joinedTerminalBase 3 0 3)
  middleStep := joinedTerminalStep i (by decide : BeforeIn joinedTerminalBase 4 3 4)
  inStep := joinedTerminalStep i (by decide : BeforeIn joinedTerminalBase 1 4 0)
  earlier := joinedRow_earlier rfl early

private theorem joinedTerminalPattern_survives {t : ℕ} (large : 3 ≤ t) {i j : Fin t} (early : i < j) :
    (joinedTerminalPattern early).SurvivesVertexBlocks (2*t) := by
  unfold HalfSixTerminalPattern.SurvivesVertexBlocks
  change
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 0) (some (toLex (j,0))) =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 2) (some (toLex (j,0))) ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 2) (some (toLex (j,1))) =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 3) (some (toLex (j,1))) ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 3) none =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 3) none ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 3) (some (toLex (i,2))) =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 4) (some (toLex (i,2))) ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 4) (some (toLex (i,3))) =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 1) (some (toLex (i,3))) ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow i 1) none =
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 0) none ∧
    listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 3) none ≠
      listVertexBlockRank joinedTerminalRows (2*t) (joinedRow j 0) none
  simp [joinedPrivate_block large, joinedRoot_late_block,
    joinedRoot_early_block (a := 0) _ (Or.inl rfl), joinedRoot_early_block (a := 1) _ (Or.inr rfl)]

private theorem joinedRoot_late_offset {t : ℕ} (i : Fin t) :
    degreeOccurrenceRank joinedTerminalRows (joinedRow i 3) none % (2*t) = i.val := by
  rw [joinedRoot_late_rank, Nat.add_mod, Nat.mod_self, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (show i.val < 2*t by have := i.isLt; omega)]

private theorem joinedRoot_out_row {t : ℕ} {r : JoinedTerminalRow t} {y : JoinedTerminalVertex t}
    (step : BeforeIn joinedTerminalRows r none y) : ∃ j, r = joinedRow j 3 := by
  have no0 : ∀ y : Fin 5, ¬ BeforeIn joinedTerminalBase 0 0 y := by decide +kernel
  have no1 : ∀ y : Fin 5, ¬ BeforeIn joinedTerminalBase 1 0 y := by decide +kernel
  obtain ⟨j,h | h | h⟩ := joinedRoot_incident.mp step.1
  · subst r
    exact (no0 _ (joinedTerminal_steps _ step)).elim
  · subst r
    exact (no1 _ (joinedTerminal_steps _ step)).elim
  · exact ⟨j,h⟩

private theorem joinedRoot_role3_of_block1 {t : ℕ} {r : JoinedTerminalRow t}
    (on : (none : JoinedTerminalVertex t) ∈ joinedTerminalRows r)
    (rank : listVertexBlockRank joinedTerminalRows (2*t) r none = 1) :
    ∃ j, r = joinedRow j 3 := by
  obtain ⟨j,h | h | h⟩ := joinedRoot_incident.mp on
  · subst r
    rw [joinedRoot_early_block j (Or.inl rfl)] at rank
    contradiction
  · subst r
    rw [joinedRoot_early_block j (Or.inr rfl)] at rank
    contradiction
  · exact ⟨j,h⟩

/-- The residual graph can be a complete graph of arbitrary size even
though the original family is half-free at every cutoff. Its remaining
vertices correspond to the later occurrences outside the band. -/
theorem halfSixResidualTerminalPairs_clique {t span : ℕ} (large : 3 ≤ t) :
    ∃ (rows : JoinedTerminalRow t → List (JoinedTerminalVertex t))
      (cell : Fin t ↪ (JoinedTerminalRow t × JoinedTerminalVertex t)),
      (∀ i, (rows i).Nodup) ∧
      (∀ k, HalfBridgeFree (BeforeIn rows) k) ∧
      (∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
      ∀ cells, cells ∈ halfSixResidualTerminalPairs rows (2*t) span ↔
        ∃ i j : Fin t, span ≤ i.val ∧ i < j ∧ cells = {cell i, cell j} := by
  classical
  let cell : Fin t ↪ (JoinedTerminalRow t × JoinedTerminalVertex t) :=
    ⟨fun i => (joinedRow i 3,none),fun _ _ h => (joinedRow_injective (congrArg Prod.fst h)).1⟩
  refine ⟨joinedTerminalRows,cell,joinedTerminal_rows_simple,joinedTerminal_halfFree,
    (fun {_ _ _ _} => joinedTerminal_unique),?_⟩
  intro cells
  constructor
  · intro member
    obtain ⟨v,pattern,live,cycleBand,prefixBand,rfl⟩ := (mem_filter.mp member).2
    have root : v = none := by
      cases v with
      | none => rfl
      | some x =>
        have zero (r : JoinedTerminalRow t) :
            listVertexBlockRank joinedTerminalRows (2*t) r (some x) = 0 := by
          simpa only [Prod.eta, toLex_ofLex] using joinedPrivate_block large (ofLex x).1 (ofLex x).2 r
        exact ((live.2.2.2.2.2.2) ((zero _).trans (zero _).symm)).elim
    subst v
    obtain ⟨i,cycleRow⟩ := joinedRoot_out_row pattern.outStep
    have prefixOn : (none : JoinedTerminalVertex t) ∈ joinedTerminalRows (pattern.triangle.arc 1) :=
      Eq.mp (congrArg (fun x : JoinedTerminalVertex t => x ∈ joinedTerminalRows (pattern.triangle.arc 1))
        pattern.terminal) (pattern.triangle.arcStep 1).2.1
    have block1 := live.2.2.1.trans (cycleRow.symm ▸ joinedRoot_late_block i)
    obtain ⟨j,prefixRow⟩ := joinedRoot_role3_of_block1 prefixOn block1
    have apart : i ≠ j := fun eq => pattern.arc_ne_cycle 1 0
      (prefixRow.trans ((congrArg (fun i : Fin t => joinedRow i 3) eq).symm.trans cycleRow.symm))
    rw [cycleRow, joinedRoot_late_offset] at cycleBand
    rw [prefixRow, joinedRoot_late_offset] at prefixBand
    have cellsEq : pattern.lateIncidences = {cell i, cell j} := by
      change {(pattern.cycle 0, none), (pattern.triangle.arc 1, none)} =
        {(joinedRow i 3, none),(joinedRow j 3, none)}
      rw [cycleRow,prefixRow]
      ext c
      exact Iff.rfl
    rcases lt_or_gt_of_ne apart with before | after
    · exact ⟨i,j,cycleBand,before,cellsEq⟩
    · exact ⟨j,i,prefixBand,after,cellsEq.trans (pair_comm _ _)⟩
  · rintro ⟨i,j,enough,early,rfl⟩
    refine mem_filter.mpr ⟨mem_univ _,none,joinedTerminalPattern early,joinedTerminalPattern_survives large early,
      ?_,?_,rfl⟩
    · change span ≤ degreeOccurrenceRank joinedTerminalRows (joinedRow i 3) none % (2*t)
      simpa only [joinedRoot_late_offset] using enough
    · change span ≤ degreeOccurrenceRank joinedTerminalRows (joinedRow j 3) none % (2*t)
      rw [joinedRoot_late_offset]
      exact enough.trans early.le


/-- On the clique construction, a cover must have at least one fewer
incidences than the number of surviving rows. A disjoint packing uses
two of those rows for each of its edges. -/
theorem halfSixResidualTerminalPairs_cover_vs_packing {span q : ℕ} (large : 3 ≤ span+q) :
    ∃ rows : JoinedTerminalRow (span+q) → List (JoinedTerminalVertex (span+q)),
      (∀ i, (rows i).Nodup) ∧ (∀ k, HalfBridgeFree (BeforeIn rows) k) ∧
      (∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
      (∀ deleted, (∀ cells ∈ halfSixResidualTerminalPairs rows (2*(span+q)) span,
        (cells ∩ deleted).Nonempty) → q ≤ deleted.card+1) ∧
      ∀ packing ⊆ halfSixResidualTerminalPairs rows (2*(span+q)) span,
        (packing : Set (Finset (JoinedTerminalRow (span+q) × JoinedTerminalVertex (span+q)))).PairwiseDisjoint id → 2*packing.card ≤ q := by
  classical
  obtain ⟨rows,cell,simple,free,unique,clique⟩ := halfSixResidualTerminalPairs_clique (span := span) large
  let active := (univ : Finset (Fin q)).map
    ⟨fun i => cell ⟨span+i.val, by have := i.isLt; omega⟩,
      fun i j eq => Fin.ext (by have same := congrArg Fin.val (cell.injective eq); simp at same; exact same)⟩
  have active_iff (a : JoinedTerminalRow (span+q) × JoinedTerminalVertex (span+q)) :
      a ∈ active ↔ ∃ i : Fin (span+q), span ≤ i.val ∧ a = cell i := by
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact ⟨⟨span+i.val, by have := i.isLt; omega⟩, Nat.le_add_right span i.val, rfl⟩
    · rintro ⟨i,lower,rfl⟩
      have inside : i.val-span < q := by have := i.isLt; omega
      apply mem_map.mpr
      refine ⟨⟨i.val-span,inside⟩,mem_univ _,congrArg cell ?_⟩
      exact Fin.ext (by simp only; omega)
  have acard : active.card = q := by simp [active]
  refine ⟨rows,simple,free,(fun {_ _ _ _} => unique),?_,?_⟩
  · intro deleted covers
    have remain : (active \ deleted).card ≤ 1 := by
      by_contra! wrong
      obtain ⟨a,ha,b,hb,different⟩ := one_lt_card.mp wrong
      obtain ⟨i,li,rfl⟩ := (active_iff a).mp (mem_sdiff.mp ha).1
      obtain ⟨j,lj,rfl⟩ := (active_iff b).mp (mem_sdiff.mp hb).1
      have edge : ({cell i, cell j} : Finset _) ∈ halfSixResidualTerminalPairs rows (2*(span+q)) span := by
        rcases lt_or_gt_of_ne (fun eq => different (congrArg cell eq)) with before | after
        · exact (clique _).mpr ⟨i,j,li,before,rfl⟩
        · exact (clique _).mpr ⟨j,i,lj,after,pair_comm _ _⟩
      obtain ⟨x,inside⟩ := covers _ edge
      rcases mem_insert.mp (mem_inter.mp inside).1 with rfl | last
      · exact (mem_sdiff.mp ha).2 (mem_inter.mp inside).2
      · obtain rfl := mem_singleton.mp last
        exact (mem_sdiff.mp hb).2 (mem_inter.mp inside).2
    have total := card_sdiff_add_card_inter active deleted
    have cap := card_le_card (inter_subset_right (s₁ := active) (s₂ := deleted))
    omega
  · intro packing supported apart
    have unionSupport : packing.biUnion id ⊆ active := by
      intro a h
      obtain ⟨cells,on,within⟩ := mem_biUnion.mp h
      obtain ⟨i,j,fit,early,rfl⟩ := (clique _).mp (supported on)
      rcases mem_insert.mp within with rfl | second
      · exact (active_iff _).mpr ⟨i,fit,rfl⟩
      · obtain rfl := mem_singleton.mp second
        exact (active_iff _).mpr ⟨j,fit.trans early.le,rfl⟩
    calc
      2*packing.card = (packing.biUnion id).card := by
        rw [card_biUnion apart]
        simp only [id_eq]
        rw [sum_congr rfl (fun cells on => halfSixResidualTerminalPairs_card (supported on)),sum_const,
          smul_eq_mul,Nat.mul_comm]
      _ ≤ q := (card_le_card unionSupport).trans_eq acard

end OnlineReachabilityPreservers.SourceAudit
