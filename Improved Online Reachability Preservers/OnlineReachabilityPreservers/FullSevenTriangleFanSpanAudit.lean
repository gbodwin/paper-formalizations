import OnlineReachabilityPreservers.FullSevenExactExposedSpans
import OnlineReachabilityPreservers.RegularBridgeFreePaths
import OnlineReachabilityPreservers.HighGirthJointIncidenceCover
import OnlineReachabilityPreservers.FullSevenSplitTriangleCover

/-! Two hubs and their satellites give dense examples where counting
cyclic-pair spans or exposed pairs exceeds the repair budget. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- The two hubs and one row for each pair of spokes. -/
inductive TriangleFanRow (k : ℕ) where
  | firstHub
  | lastHub
  | satellite (i : Fin k)
deriving DecidableEq

/-- The shared hub label, spoke labels, and five private labels per satellite. -/
inductive TriangleFanVertex (k : ℕ) where
  | center
  | firstSpoke (i : Fin k)
  | lastSpoke (i : Fin k)
  | privateLabel (i : Fin k) (j : Fin 5)
deriving DecidableEq

open TriangleFanRow TriangleFanVertex
open scoped Sigma.Lex

/-- The two hubs see the spokes in the same order, and each satellite
goes from its first-hub spoke to its last-hub spoke. -/
def triangleFanRows (k : ℕ) : TriangleFanRow k → List (TriangleFanVertex k)
  | firstHub => center :: (List.finRange k).map firstSpoke
  | lastHub => (List.finRange k).map lastSpoke ++ [center]
  | satellite i => firstSpoke i :: (List.finRange 5).map (privateLabel i) ++ [lastSpoke i]

theorem triangleFanRows_mem_firstHub {k : ℕ} {x : TriangleFanVertex k} :
    x ∈ triangleFanRows k firstHub ↔ x = center ∨ ∃ i, x = firstSpoke i := by
  simp only [triangleFanRows, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  aesop

theorem triangleFanRows_mem_lastHub {k : ℕ} {x : TriangleFanVertex k} :
    x ∈ triangleFanRows k lastHub ↔ x = center ∨ ∃ i, x = lastSpoke i := by
  simp only [triangleFanRows, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
  aesop

theorem triangleFanRows_mem_satellite {k : ℕ} {i : Fin k} {x : TriangleFanVertex k} :
    x ∈ triangleFanRows k (satellite i) ↔
      x = firstSpoke i ∨ x = lastSpoke i ∨ ∃ j, x = privateLabel i j := by
  simp only [triangleFanRows, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and]
  aesop

private theorem triangleFan_idxOf_map_finRange {k : ℕ} {V : Type*} [DecidableEq V]
    (f : Fin k → V) (injective : Function.Injective f) (i : Fin k) :
    ((List.finRange k).map f).idxOf (f i) = i.val := by
  have inside := List.idxOf_lt_length_of_mem (List.mem_finRange i)
  have imageInside : (List.finRange k).idxOf i < ((List.finRange k).map f).length := by
    simpa only [List.length_map] using inside
  have rank := ((List.nodup_finRange k).map injective).idxOf_getElem
    (i := (List.finRange k).idxOf i) imageInside
  rw [List.getElem_map, List.getElem_idxOf inside, List.idxOf_finRange] at rank
  exact rank

theorem triangleFanRows_firstHub_index {k : ℕ} (i : Fin k) :
    (triangleFanRows k firstHub).idxOf (firstSpoke i) = i.val+1 := by
  rw [triangleFanRows, List.idxOf_cons_ne _ (show center ≠ firstSpoke i by simp),
    triangleFan_idxOf_map_finRange firstSpoke (fun _ _ eq => firstSpoke.inj eq)]

theorem triangleFanRows_lastHub_index {k : ℕ} (i : Fin k) :
    (triangleFanRows k lastHub).idxOf (lastSpoke i) = i.val := by
  rw [triangleFanRows, List.idxOf_append_of_mem (by simp),
    triangleFan_idxOf_map_finRange lastSpoke (fun _ _ eq => lastSpoke.inj eq)]

theorem triangleFanRows_satellite_first_index {k : ℕ} (i : Fin k) :
    (triangleFanRows k (satellite i)).idxOf (firstSpoke i) = 0 := by
  simp [triangleFanRows]

theorem triangleFanRows_satellite_last_index {k : ℕ} (i : Fin k) :
    (triangleFanRows k (satellite i)).idxOf (lastSpoke i) = 6 := by
  have absent : lastSpoke i ∉ (List.finRange 5).map (privateLabel i) := by simp
  simp [triangleFanRows, List.idxOf_cons_ne _ (show firstSpoke i ≠ lastSpoke i by simp),
    List.idxOf_append_of_notMem absent]


theorem triangleFanRows_simple {k : ℕ} (row : TriangleFanRow k) :
    (triangleFanRows k row).Nodup := by
  cases row with
  | firstHub =>
    exact List.nodup_cons.mpr ⟨by simp,
      (List.nodup_finRange k).map (fun _ _ eq => firstSpoke.inj eq)⟩
  | lastHub =>
    rw [triangleFanRows, List.nodup_append]
    exact ⟨(List.nodup_finRange k).map (fun _ _ eq => lastSpoke.inj eq), by simp, by simp⟩
  | satellite i =>
    rw [triangleFanRows, List.cons_append, List.nodup_cons, List.nodup_append]
    exact ⟨by simp, (List.nodup_finRange 5).map (fun _ _ eq => (privateLabel.inj eq).2),
      by simp, by simp⟩

theorem triangleFanRows_length {k : ℕ} (row : TriangleFanRow k) :
    (triangleFanRows k row).length = match row with
      | firstHub | lastHub => k+1
      | satellite _ => 7 := by
  cases row <;> simp [triangleFanRows]


theorem triangleFanRows_satellite_contact {k : ℕ} {i : Fin k} {row : TriangleFanRow k}
    {x : TriangleFanVertex k} (different : row ≠ satellite i)
    (sat : x ∈ triangleFanRows k (satellite i)) (other : x ∈ triangleFanRows k row) :
    (x = firstSpoke i ∧ row = firstHub) ∨ (x = lastSpoke i ∧ row = lastHub) := by
  cases row with
  | firstHub =>
    rw [triangleFanRows_mem_firstHub] at other
    rw [triangleFanRows_mem_satellite] at sat
    aesop
  | lastHub =>
    rw [triangleFanRows_mem_lastHub] at other
    rw [triangleFanRows_mem_satellite] at sat
    aesop
  | satellite j =>
    rw [triangleFanRows_mem_satellite] at sat other
    aesop

theorem triangleFanRows_lastHub_center_index {k : ℕ} :
    (triangleFanRows k lastHub).idxOf center = k := by
  have absent : (center : TriangleFanVertex k) ∉ (List.finRange k).map lastSpoke := by simp
  simp [triangleFanRows, List.idxOf_append_of_notMem absent]

theorem triangleFanRows_firstHub_no_incoming_center {k : ℕ} {x : TriangleFanVertex k} :
    ¬ Before (triangleFanRows k) firstHub x center := by
  intro comparison
  have before := comparison.2.2
  change _ < (triangleFanRows k firstHub).idxOf center at before
  simp [triangleFanRows] at before

theorem triangleFanRows_lastHub_no_outgoing_center {k : ℕ} {x : TriangleFanVertex k} :
    ¬ Before (triangleFanRows k) lastHub center x := by
  intro comparison
  have before := comparison.2.2
  change (triangleFanRows k lastHub).idxOf center < _ at before
  rcases triangleFanRows_mem_lastHub.mp comparison.2.1 with rfl | ⟨i,rfl⟩
  · exact Nat.lt_irrefl _ before
  · rw [triangleFanRows_lastHub_center_index, triangleFanRows_lastHub_index] at before
    omega

theorem triangleFanRows_satellite_no_incoming_first {k : ℕ} {i : Fin k} {x : TriangleFanVertex k} :
    ¬ Before (triangleFanRows k) (satellite i) x (firstSpoke i) := by
  intro comparison
  exact (Nat.not_lt_zero _) (triangleFanRows_satellite_first_index i ▸ comparison.2.2)

theorem triangleFanRows_satellite_no_outgoing_last {k : ℕ} {i : Fin k} {x : TriangleFanVertex k} :
    ¬ Before (triangleFanRows k) (satellite i) (lastSpoke i) x := by
  intro comparison
  have before := comparison.2.2
  rw [triangleFanRows_satellite_last_index] at before
  have inside := List.idxOf_lt_length_of_mem comparison.2.1
  rw [triangleFanRows_length] at inside
  change _ < 7 at inside
  omega


theorem triangleFanRows_at_firstSpoke {k : ℕ} {i : Fin k} {row : TriangleFanRow k}
    (inside : firstSpoke i ∈ triangleFanRows k row) :
    row = firstHub ∨ row = satellite i := by
  cases row with
  | firstHub => exact Or.inl rfl
  | lastHub => simp [triangleFanRows_mem_lastHub] at inside
  | satellite j =>
    have equal : i = j := by simpa [triangleFanRows_mem_satellite] using inside
    exact Or.inr (congrArg satellite equal.symm)

theorem triangleFanRows_at_lastSpoke {k : ℕ} {i : Fin k} {row : TriangleFanRow k}
    (inside : lastSpoke i ∈ triangleFanRows k row) :
    row = lastHub ∨ row = satellite i := by
  cases row with
  | firstHub => simp [triangleFanRows_mem_firstHub] at inside
  | lastHub => exact Or.inl rfl
  | satellite j =>
    have equal : i = j := by simpa [triangleFanRows_mem_satellite] using inside
    exact Or.inr (congrArg satellite equal.symm)

theorem triangleFanRows_hubs_common {k : ℕ} {x : TriangleFanVertex k}
    (first : x ∈ triangleFanRows k firstHub) (last : x ∈ triangleFanRows k lastHub) :
    x = center := by
  rw [triangleFanRows_mem_firstHub] at first
  rw [triangleFanRows_mem_lastHub] at last
  aesop

/-- A competing chain cannot use a hub as river. For a satellite
river it would need to visit a later satellite via the first hub and
an earlier satellite via the last hub, with distinct row visits. -/
theorem triangleFanRows_fullFree (k cutoff : ℕ) : BridgeFree (Before (triangleFanRows k)) cutoff := by
  intro d _
  refine ⟨fun bridge => ?_⟩
  let start := bridge.vertex 0
  let finish := bridge.vertex (Fin.last (d+1))
  have river : Before (triangleFanRows k) bridge.river start finish := bridge.riverStep
  have first : Before (triangleFanRows k) (bridge.arc 0) start (bridge.vertex (0 : Fin (d+1)).succ) :=
    bridge.arcStep 0
  have last : Before (triangleFanRows k) (bridge.arc (Fin.last d))
      (bridge.vertex (Fin.last d).castSucc) finish := bridge.arcStep (Fin.last d)
  cases riverCase : bridge.river with
  | firstHub =>
    rw [riverCase] at river
    rcases triangleFanRows_mem_firstHub.mp river.2.1 with atCenter | ⟨i, atSpoke⟩
    · exact triangleFanRows_firstHub_no_incoming_center (atCenter ▸ river)
    · have inLast : firstSpoke i ∈ triangleFanRows k (bridge.arc (Fin.last d)) := atSpoke ▸ last.2.1
      rcases triangleFanRows_at_firstSpoke inLast with same | sat
      · exact bridge.river_ne_arc _ (riverCase.trans same.symm)
      · rw [sat, atSpoke] at last
        exact triangleFanRows_satellite_no_incoming_first last
  | lastHub =>
    rw [riverCase] at river
    rcases triangleFanRows_mem_lastHub.mp river.1 with atCenter | ⟨i, atSpoke⟩
    · exact triangleFanRows_lastHub_no_outgoing_center (atCenter ▸ river)
    · have inFirst : lastSpoke i ∈ triangleFanRows k (bridge.arc 0) := atSpoke ▸ first.1
      rcases triangleFanRows_at_lastSpoke inFirst with same | sat
      · exact bridge.river_ne_arc _ (riverCase.trans same.symm)
      · rw [sat, atSpoke] at first
        exact triangleFanRows_satellite_no_outgoing_last first
  | satellite i =>
    rw [riverCase] at river
    have firstDifferent : bridge.arc 0 ≠ satellite i :=
      fun equal => bridge.river_ne_arc 0 (riverCase.trans equal.symm)
    have lastDifferent : bridge.arc (Fin.last d) ≠ satellite i :=
      fun equal => bridge.river_ne_arc _ (riverCase.trans equal.symm)
    obtain ⟨startAt, firstAt⟩ : start = firstSpoke i ∧ bridge.arc 0 = firstHub := by
      rcases triangleFanRows_satellite_contact firstDifferent river.1 first.1 with left | right
      · exact left
      · exact (triangleFanRows_satellite_no_outgoing_last (right.1 ▸ river)).elim
    obtain ⟨finishAt, lastAt⟩ : finish = lastSpoke i ∧ bridge.arc (Fin.last d) = lastHub := by
      rcases triangleFanRows_satellite_contact lastDifferent river.2.1 last.2.1 with left | right
      · exact (triangleFanRows_satellite_no_incoming_first (left.1 ▸ river)).elim
      · exact right
    have interiorSat {t : Fin (d+1)} (lo : 0 < t.val) (hi : t.val < d) :
        ∃ j, bridge.arc t = satellite j := by
      cases h : bridge.arc t with
      | firstHub =>
        have pos := congrArg Fin.val (bridge.distinctArcs (h.trans firstAt.symm))
        change t.val = 0 at pos
        omega
      | lastHub =>
        have pos := congrArg Fin.val (bridge.distinctArcs (h.trans lastAt.symm))
        simp at pos
        omega
      | satellite j => exact ⟨j,rfl⟩
    have atMost : d ≤ 2 := by
      by_contra! large
      let a : Fin (d+1) := ⟨1,by omega⟩
      let b : Fin (d+1) := ⟨2,by omega⟩
      obtain ⟨j,hj⟩ := interiorSat (t := a) (by simp [a]) (by change 1 < d; omega)
      obtain ⟨l,hl⟩ := interiorSat (t := b) (by simp [b]) (by simpa [b] using large)
      have adjacent : a.succ = b.castSucc := Fin.ext rfl
      have x := (bridge.arcStep a).2.1
      have y := (bridge.arcStep b).1
      rw [hj, adjacent] at x
      have other := triangleFanRows_satellite_contact
        (show bridge.arc b ≠ satellite j from fun equal =>
          (show b ≠ a by intro eq; have impossible := congrArg Fin.val eq; change 2 = 1 at impossible; omega) (bridge.distinctArcs (equal.trans hj.symm))) x y
      rw [hl] at other
      aesop
    have sizes : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases sizes with rfl | rfl | rfl
    · have impossible := firstAt.symm.trans lastAt
      cases impossible
    · have adjacent : (0 : Fin 2).succ = (Fin.last 1).castSucc := by decide
      rw [firstAt, startAt, adjacent] at first
      rw [lastAt] at last
      have centerHere := triangleFanRows_hubs_common first.2.1 last.1
      exact triangleFanRows_firstHub_no_incoming_center (centerHere ▸ first)
    · obtain ⟨j, middleAt⟩ := interiorSat (t := (1:Fin 3)) (by decide) (by decide)
      have beforeMiddle : (0:Fin 3).succ = (1:Fin 3).castSucc := by decide
      have afterMiddle : (1:Fin 3).succ = (Fin.last 2).castSucc := by decide
      rw [firstAt, startAt, beforeMiddle] at first
      rw [lastAt, finishAt, ← afterMiddle] at last
      have middle := bridge.arcStep (1:Fin 3)
      rw [middleAt] at middle
      have left := triangleFanRows_satellite_contact (row := (firstHub : TriangleFanRow k))
        (by simp) middle.1 first.2.1
      have right := triangleFanRows_satellite_contact (row := (lastHub : TriangleFanRow k))
        (by simp) middle.2.1 last.1
      have leftPoint := left.resolve_right (by simp)
      have rightPoint := right.resolve_left (by simp)
      rw [leftPoint.1] at first
      rw [rightPoint.1] at last
      have up := first.2.2
      have down := last.2.2
      rw [triangleFanRows_firstHub_index, triangleFanRows_firstHub_index] at up
      rw [triangleFanRows_lastHub_index, triangleFanRows_lastHub_index] at down
      omega


theorem triangleFanRows_unique {k : ℕ} {i j : TriangleFanRow k} {x y : TriangleFanVertex k}
    (different : i ≠ j) (xi : x ∈ triangleFanRows k i) (xj : x ∈ triangleFanRows k j)
    (yi : y ∈ triangleFanRows k i) (yj : y ∈ triangleFanRows k j) : x = y := by
  cases i with
  | firstHub =>
    cases j with
    | firstHub => exact (different rfl).elim
    | lastHub => exact (triangleFanRows_hubs_common xi xj).trans (triangleFanRows_hubs_common yi yj).symm
    | satellite r =>
      have xeq := (triangleFanRows_satellite_contact different xj xi).resolve_right (by simp)
      have yeq := (triangleFanRows_satellite_contact different yj yi).resolve_right (by simp)
      exact xeq.1.trans yeq.1.symm
  | lastHub =>
    cases j with
    | firstHub => exact (triangleFanRows_hubs_common xj xi).trans (triangleFanRows_hubs_common yj yi).symm
    | lastHub => exact (different rfl).elim
    | satellite r =>
      have xeq := (triangleFanRows_satellite_contact different xj xi).resolve_left (by simp)
      have yeq := (triangleFanRows_satellite_contact different yj yi).resolve_left (by simp)
      exact xeq.1.trans yeq.1.symm
  | satellite r =>
    rcases triangleFanRows_satellite_contact different.symm xi xj with xeq | xeq
    · have yeq := (triangleFanRows_satellite_contact different.symm yi yj).resolve_right (by simp [xeq.2])
      exact xeq.1.trans yeq.1.symm
    · have yeq := (triangleFanRows_satellite_contact different.symm yi yj).resolve_left (by simp [xeq.2])
      exact xeq.1.trans yeq.1.symm

private theorem triangleFanRows_firstHub_center_index {k : ℕ} :
    (triangleFanRows k firstHub).idxOf center = 0 := by
  simp [triangleFanRows]

/-- Each satellite supplies the three comparisons of a cyclic triangle. -/
theorem triangleFanRows_cyclic_steps {k : ℕ} (i : Fin k) :
    Before (triangleFanRows k) firstHub center (firstSpoke i) ∧
    Before (triangleFanRows k) (satellite i) (firstSpoke i) (lastSpoke i) ∧
    Before (triangleFanRows k) lastHub (lastSpoke i) center := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [triangleFanRows_mem_firstHub]
  · simp [triangleFanRows_mem_firstHub]
  · rw [triangleFanRows_firstHub_center_index, triangleFanRows_firstHub_index]; omega
  · simp [triangleFanRows_mem_satellite]
  · simp [triangleFanRows_mem_satellite]
  · rw [triangleFanRows_satellite_first_index, triangleFanRows_satellite_last_index]; decide
  · simp [triangleFanRows_mem_lastHub]
  · simp [triangleFanRows_mem_lastHub]
  · rw [triangleFanRows_lastHub_index, triangleFanRows_lastHub_center_index]; exact i.isLt

/- Relabel each local template inside one regular high-girth support. -/

private def triangleFanRowEquiv (k : ℕ) : TriangleFanRow k ≃ Fin k ⊕ Fin 2 where
  toFun
    | satellite i => .inl i
    | firstHub => .inr 0
    | lastHub => .inr 1
  invFun
    | .inl i => satellite i
    | .inr i => if i = 0 then firstHub else lastHub
  left_inv := by intro i; cases i <;> simp
  right_inv := by intro i; rcases i with i | i; · rfl
                  fin_cases i <;> simp

private def triangleFanRowIndex (k : ℕ) : TriangleFanRow k ≃ Fin (k+2) :=
  (triangleFanRowEquiv k).trans finSumFinEquiv

private def triangleFanVertexEquiv (k : ℕ) :
    TriangleFanVertex k ≃ Fin k ⊕ (Fin k ⊕ ((Fin k × Fin 5) ⊕ Unit)) where
  toFun
    | firstSpoke i => .inl i
    | lastSpoke i => .inr (.inl i)
    | privateLabel i j => .inr (.inr (.inl (i,j)))
    | center => .inr (.inr (.inr ()))
  invFun
    | .inl i => firstSpoke i
    | .inr (.inl i) => lastSpoke i
    | .inr (.inr (.inl (i,j))) => privateLabel i j
    | .inr (.inr (.inr ())) => center
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (i | i | ⟨i,j⟩ | ⟨⟩) <;> rfl

private instance (k : ℕ) : Fintype (TriangleFanVertex k) :=
  Fintype.ofEquiv _ (triangleFanVertexEquiv k).symm

private noncomputable def triangleFanLabelIndex (k : ℕ) : TriangleFanVertex k ≃ Fin (7*k+1) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_congr (triangleFanVertexEquiv k)]; simp; omega)

private abbrev triangleFanTemplate (k : ℕ) : Fin (k+2) → List (TriangleFanVertex k) :=
  triangleFanRows k ∘ (triangleFanRowIndex k).symm

private theorem triangleFanTemplate_fullFree (k cutoff : ℕ) :
    BridgeFree (Before (triangleFanTemplate k)) cutoff := by
  intro d short
  refine ⟨fun b => (triangleFanRows_fullFree k cutoff short).false ?_⟩
  exact b.mapPaths (triangleFanRowIndex k).symm (triangleFanRowIndex k).symm.injective
    (fun _ _ _ comparison => comparison)

private theorem triangleFanTemplate_mass (k : ℕ) : (∑ i, (triangleFanTemplate k i).length) = 9*k+2 := by
  change (∑ i, (triangleFanRows k ((triangleFanRowEquiv k).symm (finSumFinEquiv.symm i))).length) = _
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => (triangleFanRows k ((triangleFanRowEquiv k).symm x)).length)
    (fun i => rfl), Fintype.sum_sum_type]
  have sat (i : Fin k) : (triangleFanRows k ((triangleFanRowEquiv k).symm (.inl i))).length = 7 :=
    triangleFanRows_length (satellite i)
  simp only [sat, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change k*7 + ((triangleFanRows k firstHub).length + (triangleFanRows k lastHub).length) = _
  rw [triangleFanRows_length, triangleFanRows_length]
  simp
  omega


private abbrev triangleFanGlued {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N) :=
  supportTemplateRows (triangleFanTemplate k) embed

private abbrev triangleFanGluedRow {N k : ℕ} (g : Fin N) (r : TriangleFanRow k) : Fin (N*(k+2)) :=
  finProdFinEquiv (g, triangleFanRowIndex k r)

private theorem triangleFanGlued_at {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N)
    (g : Fin N) (r : TriangleFanRow k) :
    triangleFanGlued embed (triangleFanGluedRow g r) = (triangleFanRows k r).map (embed g) := by
  unfold triangleFanGlued supportTemplateRows triangleFanGluedRow triangleFanTemplate
  change (triangleFanRows k ((triangleFanRowIndex k).symm
    (finProdFinEquiv.symm (finProdFinEquiv (g, triangleFanRowIndex k r))).2)).map
      (embed (finProdFinEquiv.symm (finProdFinEquiv (g, triangleFanRowIndex k r))).1) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem triangleFanGluedRow_injective {N k : ℕ} :
    Function.Injective (fun p : Fin N × TriangleFanRow k => triangleFanGluedRow p.1 p.2) := by
  rintro ⟨g,r⟩ ⟨h,s⟩ eq
  have pair := finProdFinEquiv.injective eq
  exact Prod.ext (show g = h from congrArg (fun p : Fin N × Fin (k+2) => p.1) pair)
    ((triangleFanRowIndex k).injective (show triangleFanRowIndex k r = triangleFanRowIndex k s from
      congrArg (fun p : Fin N × Fin (k+2) => p.2) pair))

private theorem triangleFanGlued_before {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N)
    (g : Fin N) {r : TriangleFanRow k} {x y : TriangleFanVertex k}
    (step : Before (triangleFanRows k) r x y) :
    Before (triangleFanGlued embed) (triangleFanGluedRow g r) (embed g x) (embed g y) := by
  have mapped := listBefore_map (embed g) ((triangleFanRows_simple r).map (embed g).injective) step
  simpa only [SourceAudit.BeforeIn, triangleFanGlued_at] using mapped

private theorem triangleFanGlued_rank_eq {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N)
    (g : Fin N) {r : TriangleFanRow k} {x : TriangleFanVertex k} (on : x ∈ triangleFanRows k r) :
    (triangleFanGlued embed (triangleFanGluedRow g r)).idxOf (embed g x) =
      (triangleFanRows k r).idxOf x := by
  rw [triangleFanGlued_at]
  have inside := List.idxOf_lt_length_of_mem on
  have imageInside : (triangleFanRows k r).idxOf x < ((triangleFanRows k r).map (embed g)).length := by
    simpa only [List.length_map] using inside
  have rank := ((triangleFanRows_simple r).map (embed g).injective).idxOf_getElem
    (i := (triangleFanRows k r).idxOf x) imageInside
  rw [List.getElem_map, List.getElem_idxOf inside] at rank
  exact rank

private theorem triangleFanGlued_properties {N : ℕ} {k : ℕ}
    (embed : Fin N → TriangleFanVertex k ↪ Fin N) (support : Fin N → List (Fin N))
    (kPositive : 0 < k) (covers : ∀ g x, embed g x ∈ support g)
    (girth : (14:ℕ∞) < (pathIncidenceGraph support).egirth) :
    Function.Injective (triangleFanGlued embed) ∧
      (∀ i, triangleFanGlued embed i ≠ [] ∧ (triangleFanGlued embed i).Nodup) ∧
      BridgeFree (Before (triangleFanGlued embed)) 7 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ triangleFanGlued embed i → x ∈ triangleFanGlued embed j →
        y ∈ triangleFanGlued embed i → y ∈ triangleFanGlued embed j → x = y) ∧
      (∑ i, (triangleFanGlued embed i).length) = N*(9*k+2) := by
  have decompose (i : Fin (N*(k+2))) : ∃ g r, i = triangleFanGluedRow g r := by
    obtain ⟨⟨g,j⟩, equal⟩ := (finProdFinEquiv : Fin N × Fin (k+2) ≃ Fin (N*(k+2))).surjective i
    exact ⟨g, (triangleFanRowIndex k).symm j, by
      unfold triangleFanGluedRow
      rw [Equiv.apply_symm_apply, equal]⟩
  have valid (i : Fin (N*(k+2))) : triangleFanGlued embed i ≠ [] ∧ (triangleFanGlued embed i).Nodup := by
    obtain ⟨g,r,rfl⟩ := decompose i
    rw [triangleFanGlued_at]
    have nonempty : triangleFanRows k r ≠ [] := by cases r <;> simp [triangleFanRows]
    exact ⟨by simpa using nonempty, (triangleFanRows_simple r).map (embed g).injective⟩
  have unique {i j : Fin (N*(k+2))} {x y : Fin N} (different : i ≠ j)
      (xi : x ∈ triangleFanGlued embed i) (xj : x ∈ triangleFanGlued embed j)
      (yi : y ∈ triangleFanGlued embed i) (yj : y ∈ triangleFanGlued embed j) : x = y := by
    obtain ⟨g,r,rfl⟩ := decompose i
    obtain ⟨h,s,rfl⟩ := decompose j
    rw [triangleFanGlued_at] at xi xj yi yj
    by_cases same : g = h
    · subst h
      obtain ⟨x', hXi, rfl⟩ := List.mem_map.mp xi
      obtain ⟨y', hYi, rfl⟩ := List.mem_map.mp yi
      have hXj : x' ∈ triangleFanRows k s := by
        obtain ⟨z, on, eq⟩ := List.mem_map.mp xj
        exact (embed g).injective eq ▸ on
      have hYj : y' ∈ triangleFanRows k s := by
        obtain ⟨z, on, eq⟩ := List.mem_map.mp yj
        exact (embed g).injective eq ▸ on
      exact congrArg (embed g) (triangleFanRows_unique
        (fun equal => different (congrArg (triangleFanGluedRow g) equal)) hXi hXj hYi hYj)
    · have covered {g r v} (on : v ∈ (triangleFanRows k r).map (embed g)) : v ∈ support g := by
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp on
        exact covers g z
      have four : (4:ℕ∞) < (pathIncidenceGraph support).egirth := (by decide : (4:ℕ∞) < 14).trans girth
      exact pathIncidenceGraph_unique_intersections_of_egirth four same
        (covered xi) (covered xj) (covered yi) (covered yj)
  refine ⟨?_, valid, ?_, @unique, ?_⟩
  · intro i j eq
    by_contra different
    have long : 2 ≤ (triangleFanGlued embed i).length := by
      obtain ⟨g,r,rfl⟩ := decompose i
      rw [triangleFanGlued_at, List.length_map, triangleFanRows_length]
      cases r <;> simp <;> omega
    let x := (triangleFanGlued embed i)[0]'(by omega)
    let y := (triangleFanGlued embed i)[1]'(by omega)
    have xi : x ∈ triangleFanGlued embed i := List.getElem_mem _
    have yi : y ∈ triangleFanGlued embed i := List.getElem_mem _
    have equal := unique different xi (eq ▸ xi) yi (eq ▸ yi)
    have distinct := (valid i).2.getElem_inj_iff.mp equal
    omega
  · let localNonempty : Nonempty (TriangleFanVertex k) := ⟨center⟩
    exact supportTemplateRows_fullFree (triangleFanTemplate k) embed support
      (fun i => triangleFanRows_simple _) (triangleFanTemplate_fullFree k 7) covers girth
  · rw [supportTemplateRows_total_length, triangleFanTemplate_mass]

/- Count only pairs with one hub and a satellite at distance at least 35. -/

private def triangleFanChargeHub : Bool → TriangleFanRow 500
  | false => firstHub
  | true => lastHub

private def triangleFanSaturatedSatellite : Bool → Fin 466 → Fin 500
  | false, i => ⟨i.val+34, by omega⟩
  | true, i => ⟨465-i.val, by omega⟩

private def triangleFanChargePairs (N : ℕ) : Fin N × Bool × Fin 466 ↪ Fin (N*502) × Fin (N*502) where
  toFun p := (triangleFanGluedRow p.1 (triangleFanChargeHub p.2.1),
    triangleFanGluedRow p.1 (satellite (triangleFanSaturatedSatellite p.2.1 p.2.2)))
  inj' := by
    rintro ⟨g,b,i⟩ ⟨h,c,j⟩ same
    have hubs := triangleFanGluedRow_injective (N := N) (k := 500)
      (a₁ := (g, triangleFanChargeHub b)) (a₂ := (h, triangleFanChargeHub c)) (congrArg Prod.fst same)
    have sats := triangleFanGluedRow_injective (N := N) (k := 500)
      (a₁ := (g, satellite (triangleFanSaturatedSatellite b i)))
      (a₂ := (h, satellite (triangleFanSaturatedSatellite c j))) (congrArg Prod.snd same)
    have owners : g = h := congrArg Prod.fst hubs
    have hubEq : triangleFanChargeHub b = triangleFanChargeHub c := congrArg Prod.snd hubs
    have satelliteEq := satellite.inj (congrArg Prod.snd sats)
    have color : b = c := by cases b <;> cases c <;> simp_all [triangleFanChargeHub]
    subst h c
    have value := congrArg Fin.val satelliteEq
    have indices : i = j := Fin.ext (by cases b <;> simp [triangleFanSaturatedSatellite] at value <;> omega)
    rw [indices]

private theorem triangleFan_span_is_full_of_step {I V : Type*} [DecidableEq V]
    {paths : I → List V} {i j : I} {x y : V} {L : ℕ}
    (step : CyclicTriangleClosingStep paths i j x y)
    (enough : (paths i).idxOf x+L ≤ (paths i).idxOf y) :
    min L (cyclicTriangleRowUpper paths (i,j)-cyclicTriangleRowLower paths (i,j)) = L := by
  obtain ⟨low, high⟩ := cyclicTriangleClosingStep_within step
  exact min_eq_left (by omega)

private theorem triangleFanChargePairs_witness {N : ℕ} (embed : Fin N → TriangleFanVertex 500 ↪ Fin N)
    (p : Fin N × Bool × Fin 466) :
    let paths := triangleFanGlued embed
    let pair := triangleFanChargePairs N p
    CyclicTriangleRowPair paths pair.1 pair.2 ∧ 35 < (paths pair.1).length ∧
      min 35 (cyclicTriangleRowUpper paths pair - cyclicTriangleRowLower paths pair) = 35 := by
  rcases p with ⟨g,b,i⟩
  let j := triangleFanSaturatedSatellite b i
  let first := triangleFanGluedRow g (firstHub : TriangleFanRow 500)
  let last := triangleFanGluedRow g (lastHub : TriangleFanRow 500)
  let sat := triangleFanGluedRow g (satellite j)
  have hFirst := triangleFanGlued_before embed g (triangleFanRows_cyclic_steps j).1
  have hSat := triangleFanGlued_before embed g (triangleFanRows_cyclic_steps j).2.1
  have hLast := triangleFanGlued_before embed g (triangleFanRows_cyclic_steps j).2.2
  have firstSat : first ≠ sat := by
    intro equal
    have bad := congrArg Prod.snd (triangleFanGluedRow_injective (a₁ := (g,firstHub))
      (a₂ := (g,satellite j)) equal)
    simp at bad
  have lastSat : last ≠ sat := by
    intro equal
    have bad := congrArg Prod.snd (triangleFanGluedRow_injective (a₁ := (g,lastHub))
      (a₂ := (g,satellite j)) equal)
    simp at bad
  have firstLast : first ≠ last := by
    intro equal
    have bad := congrArg Prod.snd (triangleFanGluedRow_injective (a₁ := (g,firstHub))
      (a₂ := (g,lastHub)) equal)
    simp at bad
  cases b
  · change CyclicTriangleRowPair (triangleFanGlued embed) first sat ∧
      35 < (triangleFanGlued embed first).length ∧
      min 35 (cyclicTriangleRowUpper (triangleFanGlued embed) (first,sat) -
        cyclicTriangleRowLower (triangleFanGlued embed) (first,sat)) = 35
    have step : CyclicTriangleClosingStep (triangleFanGlued embed) first sat
        (embed g center) (embed g (firstSpoke j)) :=
      ⟨firstSat, hFirst, last, _, firstLast.symm, lastSat, Or.inl ⟨hSat,hLast⟩⟩
    refine ⟨step.rowPair, ?_, triangleFan_span_is_full_of_step step ?_⟩
    · rw [triangleFanGlued_at, List.length_map, triangleFanRows_length]; decide
    · rw [triangleFanGlued_rank_eq embed g (triangleFanRows_cyclic_steps j).1.1,
        triangleFanGlued_rank_eq embed g (triangleFanRows_cyclic_steps j).1.2.1,
        triangleFanRows_firstHub_center_index, triangleFanRows_firstHub_index]
      change _ ≤ i.val+34+1
      omega
  · change CyclicTriangleRowPair (triangleFanGlued embed) last sat ∧
      35 < (triangleFanGlued embed last).length ∧
      min 35 (cyclicTriangleRowUpper (triangleFanGlued embed) (last,sat) -
        cyclicTriangleRowLower (triangleFanGlued embed) (last,sat)) = 35
    have step : CyclicTriangleClosingStep (triangleFanGlued embed) last sat
        (embed g (lastSpoke j)) (embed g center) :=
      ⟨lastSat, hLast, first, _, firstLast, firstSat, Or.inr ⟨hFirst,hSat⟩⟩
    refine ⟨step.rowPair, ?_, triangleFan_span_is_full_of_step step ?_⟩
    · rw [triangleFanGlued_at, List.length_map, triangleFanRows_length]; decide
    · rw [triangleFanGlued_rank_eq embed g (triangleFanRows_cyclic_steps j).2.2.1,
        triangleFanGlued_rank_eq embed g (triangleFanRows_cyclic_steps j).2.2.2.1,
        triangleFanRows_lastHub_index, triangleFanRows_lastHub_center_index]
      change 465-i.val+35 ≤ 500
      omega

private theorem triangleFanGlued_span_lower {N : ℕ} (embed : Fin N → TriangleFanVertex 500 ↪ Fin N) :
    N*32620 ≤ cyclicTriangleSpanCharge (triangleFanGlued embed) 35 := by
  classical
  let paths := triangleFanGlued embed
  let pair := triangleFanChargePairs N
  let selected := (Finset.univ : Finset (Fin N × Bool × Fin 466)).map pair
  let eligible := (cyclicTriangleOriginalRowPairs paths).filter (fun p => 35 < (paths p.1).length)
  let weight (p : Fin (N*502) × Fin (N*502)) :=
    min 35 (cyclicTriangleRowUpper paths p - cyclicTriangleRowLower paths p)
  have sub : selected ⊆ eligible := by
    intro p on
    obtain ⟨idx,_,rfl⟩ := Finset.mem_map.mp on
    have w := triangleFanChargePairs_witness embed idx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1⟩, w.2.1⟩
  calc
    _ = ∑ idx : Fin N × Bool × Fin 466, weight (pair idx) := by
      have exactWeight (idx : Fin N × Bool × Fin 466) : weight (pair idx) = 35 :=
        (triangleFanChargePairs_witness embed idx).2.2
      simp [exactWeight, Nat.mul_assoc]
    _ = ∑ p ∈ selected, weight p := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ p ∈ eligible, weight p := Finset.sum_le_sum_of_subset sub
    _ = _ := rfl

private theorem triangleFanGlued_exposed_lower {N : ℕ} (embed : Fin N → TriangleFanVertex 500 ↪ Fin N)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ triangleFanGlued embed i → x ∈ triangleFanGlued embed j →
      y ∈ triangleFanGlued embed i → y ∈ triangleFanGlued embed j → x = y)
    (indexes : PackedPathRanks (triangleFanGlued embed))
    (ordered : ∀ i (x : {x // x ∈ triangleFanGlued embed i}),
      (indexes.rank i x).val = (triangleFanGlued embed i).idxOf x.val)
    (offset : Fin (N*502) → Fin 35) :
    N*932 ≤ (exposedCyclicTriangleRowPairs (triangleFanGlued embed)
      (packedPathPiece indexes (shiftedRankCuts (fun i => (triangleFanGlued embed i).length) offset)) (·.fst)).card := by
  classical
  let paths := triangleFanGlued embed
  let pair := triangleFanChargePairs N
  let selected := (Finset.univ : Finset (Fin N × Bool × Fin 466)).map pair
  rw [exposed_cyclic_triangle_rows_eq_crossed indexes ordered (@unique) (by decide) offset]
  apply le_trans (show N*932 ≤ selected.card by simp [selected])
  apply Finset.card_le_card
  intro p on
  obtain ⟨idx, _, rfl⟩ := Finset.mem_map.mp on
  obtain ⟨cyclic, long, weight⟩ := triangleFanChargePairs_witness embed idx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cyclic⟩, long⟩, ?_⟩
  let lo := cyclicTriangleRowLower paths (pair idx)
  let hi := cyclicTriangleRowUpper paths (pair idx)
  let shift := (offset (pair idx).1).val
  have span : 35 ≤ hi-lo := by
    change min 35 (hi-lo) = 35 at weight
    exact weight ▸ min_le_right _ _
  have orderedPair : lo+shift+35 ≤ hi+shift := by omega
  have after := Nat.div_le_div_right (c := 35) orderedPair
  rw [Nat.add_comm (lo+shift), Nat.add_div_of_dvd_right (dvd_refl 35)] at after
  norm_num at after
  change (lo+shift)/35 ≠ (hi+shift)/35
  omega

private theorem triangleFanTriangle_shares {k : ℕ}
    (cycle : DirectedRowTriangle (triangleFanRows k)) {i j : Fin 3} (different : i ≠ j) :
    ∃ v, v ∈ triangleFanRows k (cycle.row i) ∧ v ∈ triangleFanRows k (cycle.row j) := by
  have neighbors : i+1 = j ∨ j+1 = i := by fin_cases i <;> fin_cases j <;> simp_all
  rcases neighbors with next | prev
  · exact ⟨cycle.vertex j, next ▸ (cycle.step i).2.1, (cycle.step j).1⟩
  · exact ⟨cycle.vertex i, (cycle.step i).1, prev ▸ (cycle.step j).2.1⟩

private theorem triangleFanTriangle_not_two_satellites {k : ℕ}
    (cycle : DirectedRowTriangle (triangleFanRows k)) {i j : Fin 3} {a b : Fin k}
    (different : i ≠ j) (ha : cycle.row i = satellite a) (hb : cycle.row j = satellite b) : False := by
  obtain ⟨v, va, vb⟩ := triangleFanTriangle_shares cycle different
  have without : satellite b ≠ satellite a := fun eq =>
    different.symm (cycle.distinctRows (hb.trans (eq.trans ha.symm)))
  rw [ha] at va
  rw [hb] at vb
  have either := triangleFanRows_satellite_contact without va vb
  simp at either

private def triangleFanTriangleHub {k : ℕ} (first : Bool) : TriangleFanRow k :=
  if first then firstHub else lastHub

private theorem triangleFanTriangle_has_hub {k : ℕ}
    (cycle : DirectedRowTriangle (triangleFanRows k)) (first : Bool) :
    ∃ i, cycle.row i = triangleFanTriangleHub first := by
  classical
  by_contra! absent
  let other := triangleFanTriangleHub (k := k) (!first)
  let tag (i : Fin 3) : Bool := decide (cycle.row i = other)
  have satelliteOfNotOther {i : Fin 3} (notOther : cycle.row i ≠ other) :
      ∃ a, cycle.row i = satellite a := by
    have notHub := absent i
    cases h : cycle.row i with
    | firstHub => cases first <;> simp_all [other, triangleFanTriangleHub]
    | lastHub => cases first <;> simp_all [other, triangleFanTriangleHub]
    | satellite a => exact ⟨a,rfl⟩
  have injective : Function.Injective tag := by
    intro i j same
    by_contra different
    have iff : cycle.row i = other ↔ cycle.row j = other := by
      simpa only [tag, decide_eq_decide] using same
    by_cases on : cycle.row i = other
    · exact different (cycle.distinctRows (on.trans (iff.mp on).symm))
    · obtain ⟨a, ha⟩ := satelliteOfNotOther on
      obtain ⟨b, hb⟩ := satelliteOfNotOther (on ∘ iff.mpr)
      exact triangleFanTriangle_not_two_satellites cycle different ha hb
  have impossible := Fintype.card_le_of_injective tag injective
  simp at impossible

/-- Every directed triangle uses the center incidence of the first hub. -/
theorem triangleFanTriangle_covers_firstHub_center {k : ℕ}
    (cycle : DirectedRowTriangle (triangleFanRows k)) :
    ∃ i, cycle.row i = firstHub ∧ (cycle.vertex i = center ∨ cycle.vertex (i+1) = center) := by
  obtain ⟨i, first⟩ := triangleFanTriangle_has_hub cycle true
  obtain ⟨j, last⟩ := triangleFanTriangle_has_hub cycle false
  change cycle.row i = firstHub at first
  change cycle.row j = lastHub at last
  have distinct : i ≠ j := by
    intro eq
    rw [eq, last] at first
    cases first
  have neighbors : i+1 = j ∨ j+1 = i := by fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨i, first, ?_⟩
  rcases neighbors with next | prev
  · right
    have onFirst := (cycle.step i).2.1
    have onLast : cycle.vertex (i+1) ∈ triangleFanRows k lastHub := by
      rw [next, ← last]
      exact (cycle.step j).1
    rw [first] at onFirst
    exact triangleFanRows_hubs_common onFirst onLast
  · left
    have onLast := (cycle.step j).2.1
    have onFirst := (cycle.step i).1
    rw [first] at onFirst
    rw [last, prev] at onLast
    exact triangleFanRows_hubs_common onFirst onLast

/-- Erasing the center on the first hub removes all directed triangles
from the local template. -/
theorem triangleFanRows_no_triangle_after_center_erasure (k : ℕ) :
    IsEmpty (DirectedRowTriangle
      (erasePieceIncidences (triangleFanRows k) {(firstHub, center)})) := by
  refine ⟨fun cycle => ?_⟩
  let projected := cycle.project id Function.injective_id id
    (fun {i x y} => listBefore_of_sublist (triangleFanRows_simple i)
      (erasePieceIncidences_sublist (triangleFanRows k) {(firstHub, center)} i))
  obtain ⟨i, row, vertex⟩ := triangleFanTriangle_covers_firstHub_center projected
  change cycle.row i = firstHub at row
  have absent (v : TriangleFanVertex k)
      (present : v ∈ erasePieceIncidences (triangleFanRows k) {(firstHub, center)} (cycle.row i)) :
      v ≠ center := by
    intro equal
    exact (mem_erasePieceIncidences.mp present).2 (by simp [row, equal])
  rcases vertex with source | target
  · exact absent _ (cycle.step i).1 source
  · exact absent _ (cycle.step i).2.1 target


private noncomputable def triangleFanCenterMask {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N) :
    Finset (Fin (N*(k+2)) × Fin N) :=
  (Finset.univ : Finset (Fin N)).map
    { toFun := fun g => (triangleFanGluedRow g (firstHub : TriangleFanRow k), embed g center)
      inj' := by
        intro g h same
        have keys := triangleFanGluedRow_injective (a₁ := (g,firstHub)) (a₂ := (h,firstHub))
          (congrArg Prod.fst same)
        exact congrArg Prod.fst keys }

private theorem triangleFanCenterMask_card {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N) :
    (triangleFanCenterMask embed).card = N := by
  simp [triangleFanCenterMask]

private theorem triangleFanCenterMask_iff {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N)
    (g : Fin N) (r : TriangleFanRow k) (x : TriangleFanVertex k) :
    (triangleFanGluedRow g r, embed g x) ∈ triangleFanCenterMask embed ↔ r = firstHub ∧ x = center := by
  classical
  constructor
  · intro inside
    obtain ⟨h, _, eq⟩ := Finset.mem_map.mp inside
    have keyEq : triangleFanGluedRow h (firstHub : TriangleFanRow k) = triangleFanGluedRow g r :=
      congrArg Prod.fst eq
    have key := triangleFanGluedRow_injective (a₁ := (h,firstHub)) (a₂ := (g,r)) keyEq
    have same : h = g := congrArg Prod.fst key
    have hub : r = firstHub := (congrArg Prod.snd key).symm
    have labelEq : embed h center = embed g x := congrArg Prod.snd eq
    rw [same] at labelEq
    exact ⟨hub, ((embed g).injective labelEq).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact Finset.mem_map.mpr ⟨g, Finset.mem_univ _, rfl⟩

private noncomputable abbrev triangleFanErasedTemplate (k : ℕ) : Fin (k+2) → List (TriangleFanVertex k) :=
  erasePieceIncidences (triangleFanRows k) {(firstHub,center)} ∘ (triangleFanRowIndex k).symm

private theorem erase_triangleFanGlued_eq {N k : ℕ} (embed : Fin N → TriangleFanVertex k ↪ Fin N) :
    erasePieceIncidences (triangleFanGlued embed) (triangleFanCenterMask embed) =
      supportTemplateRows (triangleFanErasedTemplate k) embed := by
  classical
  funext q
  let decoder := (finProdFinEquiv : Fin N × Fin (k+2) ≃ Fin (N*(k+2))).symm
  obtain ⟨⟨g,i⟩, rfl⟩ := decoder.symm.surjective q
  let r := (triangleFanRowIndex k).symm i
  have code : finProdFinEquiv (g,i) = triangleFanGluedRow g r := by
    unfold triangleFanGluedRow r
    rw [Equiv.apply_symm_apply]
  change erasePieceIncidences (triangleFanGlued embed) (triangleFanCenterMask embed)
      (finProdFinEquiv (g,i)) =
    supportTemplateRows (triangleFanErasedTemplate k) embed (finProdFinEquiv (g,i))
  rw [code]
  have erasedAt : supportTemplateRows (triangleFanErasedTemplate k) embed (triangleFanGluedRow g r) =
      (erasePieceIncidences (triangleFanRows k) {(firstHub,center)} r).map (embed g) := by
    unfold supportTemplateRows triangleFanGluedRow triangleFanErasedTemplate
    change ((erasePieceIncidences (triangleFanRows k) {(firstHub,center)})
      ((triangleFanRowIndex k).symm (finProdFinEquiv.symm (finProdFinEquiv (g,triangleFanRowIndex k r))).2)).map
      (embed (finProdFinEquiv.symm (finProdFinEquiv (g,triangleFanRowIndex k r))).1) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [erasedAt, erasePieceIncidences, triangleFanGlued_at, erasePieceIncidences, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [triangleFanCenterMask_iff, Function.comp_apply]

private theorem triangleFanGlued_no_triangle_after_center_erasure {N k : ℕ}
    (embed : Fin N → TriangleFanVertex k ↪ Fin N) (support : Fin N → List (Fin N))
    (covers : ∀ g x, embed g x ∈ support g)
    (girth : (6:ℕ∞) < (pathIncidenceGraph support).egirth) :
    IsEmpty (DirectedRowTriangle (erasePieceIncidences (triangleFanGlued embed) (triangleFanCenterMask embed))) := by
  rw [erase_triangleFanGlued_eq]
  let localNonempty : Nonempty (TriangleFanVertex k) := ⟨center⟩
  apply supportTemplateRows_no_directed_triangle (triangleFanErasedTemplate k) embed support _ _ covers girth
  · intro i
    exact (erasePieceIncidences_sublist _ _ _).nodup (triangleFanRows_simple _)
  · refine ⟨fun cycle => (triangleFanRows_no_triangle_after_center_erasure k).false ?_⟩
    exact cycle.project (triangleFanRowIndex k).symm (triangleFanRowIndex k).symm.injective id
      (fun comparison => comparison)

/-- The dense family exceeds both numerical budgets at every shift.
A mask of one center incidence per support nevertheless covers all
directed triangles in the original rows. -/
theorem exists_dense_full_seven_large_triangle_span_with_center_mask :
    ∃ N, 0 < N ∧ ∃ paths : Fin (N*502) → List (Fin N),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) 7 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y) ∧
      (∑ i, (paths i).length) = N*4502 ∧
      8*max N (N*502) < (∑ i, (paths i).length) ∧
      4*(∑ i, (paths i).length)/(N*502) = 35 ∧
      35*(∑ i, (paths i).length) < 5*cyclicTriangleSpanCharge paths 35 ∧
      (∀ (indexes : PackedPathRanks paths)
        (_ : ∀ i (x : {x // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
        (offset : Fin (N*502) → Fin 35),
        (∑ i, (paths i).length) < 5*(exposedCyclicTriangleRowPairs paths
          (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst)).card) ∧
      ∃ deleted : Finset (Fin (N*502) × Fin N), deleted.card = N ∧
        IsEmpty (DirectedRowTriangle (erasePieceIncidences paths deleted)) ∧
        ∀ (indexes : PackedPathRanks paths)
          (_ : ∀ i (x : {x // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
          (offset : Fin (N*502) → Fin 35),
          let pieces := packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)
          HitsSixStepRepeats paths pieces (·.fst) (liftOriginalIncidenceMask pieces (·.fst) deleted) := by
  obtain ⟨N, positive, _, support, _, valid, _, length, _, girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth 3501 7 (by decide)
  let embed (g : Fin N) : TriangleFanVertex 500 ↪ Fin N :=
    (triangleFanLabelIndex 500).toEmbedding.trans
      { toFun := fun x => (support g)[x.val]'(by rw [length g]; exact x.isLt)
        inj' := fun a b equal => Fin.ext ((valid g).2.getElem_inj_iff.mp equal) }
  have covered (g : Fin N) (x : TriangleFanVertex 500) : embed g x ∈ support g := List.getElem_mem _
  have narrow : (14:ℕ∞) < (pathIncidenceGraph support).egirth := (by decide : (14:ℕ∞) < 18).trans girth
  obtain ⟨distinct, legal, free, unique, mass⟩ :=
    triangleFanGlued_properties embed support (by decide) covered narrow
  refine ⟨N, positive, triangleFanGlued embed, distinct, legal, free, @unique, mass, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mass, max_eq_right (by omega)]; omega
  · rw [mass, Nat.div_eq_iff (by omega : 0 < N*502)]
    constructor <;> omega
  · rw [mass]
    have lower := triangleFanGlued_span_lower embed
    omega
  · intro indexes ordered offset
    rw [mass]
    exact lt_of_lt_of_le (by omega : N*4502 < 5*(N*932))
      (Nat.mul_le_mul_left 5 (triangleFanGlued_exposed_lower embed (@unique) indexes ordered offset))
  · have absent := triangleFanGlued_no_triangle_after_center_erasure embed support covered
      ((by decide : (6:ℕ∞) < 14).trans narrow)
    refine ⟨triangleFanCenterMask embed, triangleFanCenterMask_card embed, absent, ?_⟩
    intro indexes ordered offset
    let cuts := shiftedRankCuts (fun i => (triangleFanGlued embed i).length) offset
    have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
    exact hitsSixStepRepeats_of_cover_split_cyclic_triangles contiguous (fun i => (legal i).2)
      (@unique) free _ (splitCyclicTriangle_originalIncidences_hit_of_no_directed_triangle contiguous
        (fun i => (legal i).2) _ absent)

/-- A dense family with unique intersections and full-bridge exclusion
through seven can exceed both the span budget and the exposed-pair
budget for every choice of shifted cuts. -/
theorem exists_dense_full_seven_large_triangle_span_and_exposure :
    ∃ N, 0 < N ∧ ∃ paths : Fin (N*502) → List (Fin N),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) 7 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y) ∧
      (∑ i, (paths i).length) = N*4502 ∧
      8*max N (N*502) < (∑ i, (paths i).length) ∧
      4*(∑ i, (paths i).length)/(N*502) = 35 ∧
      35*(∑ i, (paths i).length) < 5*cyclicTriangleSpanCharge paths 35 ∧
      ∀ (indexes : PackedPathRanks paths)
        (_ : ∀ i (x : {x // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
        (offset : Fin (N*502) → Fin 35),
        (∑ i, (paths i).length) < 5*(exposedCyclicTriangleRowPairs paths
          (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst)).card := by
  obtain ⟨N, positive, paths, distinct, legal, free, unique, mass, dense, width, span, exposed, _⟩ :=
    exists_dense_full_seven_large_triangle_span_with_center_mask
  exact ⟨N, positive, paths, distinct, legal, free, @unique, mass, dense, width, span, exposed⟩

end OnlineReachabilityPreservers
