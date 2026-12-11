import OnlineReachabilityPreservers.FullThreeLiteralFeasibility
import OnlineReachabilityPreservers.FullThreeSupportReorderingAudit

/-! A sharp mass loss for reordering subsets of a half-free spoke family.

An incoming fan with \(s\) spokes has \(3s\) incidences. Full-three
exclusion on subsets of these same supports permits at most \(2s+2\),
and an all-size full-free witness attains that bound. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open BigOperators

/-- The spoke rows arrive in tip order and point into the hub. -/
def incomingSpokeFanRows (s : ℕ) : Fin (s + 1) → List (Fin (s + 1)) :=
  Fin.lastCases ((List.finRange s).map Fin.castSucc) (fun i => [i.castSucc, Fin.last s])

private theorem incomingSpokeFan_cast {s : ℕ} (i : Fin s) :
    incomingSpokeFanRows s i.castSucc = [i.castSucc, Fin.last s] := by simp [incomingSpokeFanRows]

private theorem incomingSpokeFan_last {s : ℕ} :
    incomingSpokeFanRows s (Fin.last s) = (List.finRange s).map Fin.castSucc := by simp [incomingSpokeFanRows]

/-- The original fan has (3s) incidences. For (s \ge 2), all
rows are simple, nonempty and distinct. -/
theorem incomingSpokeFan_mass_and_literal {s : ℕ} (many : 2 ≤ s) :
    (∑ i, (incomingSpokeFanRows s i).length) = 3 * s ∧
      (∀ i, (incomingSpokeFanRows s i).Nodup ∧ incomingSpokeFanRows s i ≠ []) ∧
      Function.Injective (incomingSpokeFanRows s) := by
  constructor
  · rw [Fin.sum_univ_castSucc, incomingSpokeFan_last]
    simp [incomingSpokeFan_cast, Nat.mul_comm]
    omega
  constructor
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · simp [incomingSpokeFan_cast, Fin.castSucc_ne_last a]
    · rw [incomingSpokeFan_last]
      refine ⟨(List.nodup_finRange s).map (Fin.castSucc_injective s), ?_⟩
      intro empty
      have := congrArg List.length empty
      simp at this
      omega
  · have hasHub (i : Fin s) : Fin.last s ∈ incomingSpokeFanRows s i.castSucc := by
      simp [incomingSpokeFan_cast]
    have noHub : Fin.last s ∉ incomingSpokeFanRows s (Fin.last s) := by
      simp [incomingSpokeFan_last, List.mem_map, Fin.castSucc_ne_last]
    intro i j equal
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨b, rfl⟩ | rfl
    · simpa [incomingSpokeFan_cast] using congrArg List.head? equal
    · exact (noHub (equal ▸ hasHub a)).elim
    · exact (noHub (equal.symm ▸ hasHub b)).elim
    · rfl

private theorem incomingSpokeFan_step {s : ℕ} {i x y : Fin (s + 1)}
    (step : BeforeIn (incomingSpokeFanRows s) i x y) :
    (i = Fin.last s ∧ ∃ a b : Fin s, x = a.castSucc ∧ y = b.castSucc ∧ a < b) ∨
    ∃ a : Fin s, i = a.castSucc ∧ x = a.castSucc ∧ y = Fin.last s := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
  · refine Or.inr ⟨a, rfl, ?_⟩
    have xs := step.1
    have ys := step.2.1
    rw [incomingSpokeFan_cast] at xs ys
    simp only [List.mem_cons, List.not_mem_nil, or_false] at xs ys
    rcases xs with rfl | rfl <;> rcases ys with rfl | rfl
    · exact (listBefore_ne step rfl).elim
    · exact ⟨rfl, rfl⟩
    · have before := step.2.2
      rw [incomingSpokeFan_cast] at before
      have apart := Fin.castSucc_ne_last a
      simp [apart] at before
    · exact (listBefore_ne step rfl).elim
  · have xs := step.1
    have ys := step.2.1
    rw [incomingSpokeFan_last] at xs ys
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp xs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ys
    let project : Fin (s + 1) → Fin s := Fin.lastCases a id
    have projects : (incomingSpokeFanRows s (Fin.last s)).map project = List.finRange s := by
      rw [incomingSpokeFan_last, List.map_map]
      simp [Function.comp_def, project]
    have nodup : ((incomingSpokeFanRows s (Fin.last s)).map project).Nodup :=
      projects.symm ▸ List.nodup_finRange s
    have ordered := (listBefore_map project nodup step).2.2
    change ((incomingSpokeFanRows s (Fin.last s)).map project).idxOf (project a.castSucc) <
      ((incomingSpokeFanRows s (Fin.last s)).map project).idxOf (project b.castSucc) at ordered
    rw [projects] at ordered
    simp only [project, Fin.lastCases_castSucc, id_eq, List.idxOf_finRange] at ordered
    exact Or.inl ⟨rfl, a, b, rfl, rfl, Fin.lt_def.mpr ordered⟩

/-- The chronological spoke order makes the entire fan half-free. -/
theorem incomingSpokeFan_halfFree (s cutoff : ℕ) : HalfBridgeFree (BeforeIn (incomingSpokeFanRows s)) cutoff := by
  intro d _ bridge earlier
  have final := incomingSpokeFan_step (bridge.arcStep (Fin.last d))
  have river := incomingSpokeFan_step bridge.riverStep
  rw [Fin.succ_last] at final
  rcases river with ⟨center, _, b, _, stops, _⟩ | ⟨a, riverRow, starts, stops⟩
  · rcases final with ⟨same, _, _, _, _, _⟩ | ⟨_, _, _, hub⟩
    · exact bridge.river_ne_arc _ (center.trans same.symm)
    · exact Fin.castSucc_ne_last b (stops.symm.trans hub)
  · rcases final with ⟨_, _, b, _, whereAt, _⟩ | ⟨c, lastRow, predecessor, _⟩
    · exact Fin.castSucc_ne_last b (whereAt.symm.trans stops)
    · have beforeLast (i : Fin (d + 1)) (ne : i ≠ Fin.last d) : bridge.arc i = Fin.last s := by
        rcases incomingSpokeFan_step (bridge.arcStep i) with ⟨label, _, _, _, _, _⟩ | ⟨_, _, _, ends⟩
        · exact label
        · have same := (ends.trans stops.symm).trans (congrArg bridge.vertex (Fin.succ_last d)).symm
          exact (ne (Fin.succ_injective _ (bridge.distinctVertices same))).elim
      have short : d ≤ 1 := by
        by_contra! large
        let slot : Fin (d + 1) := ⟨1, by omega⟩
        have first : (0 : Fin (d + 1)) ≠ Fin.last d := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        have second : slot ≠ Fin.last d := by
          intro h
          have := congrArg Fin.val h
          simp [slot] at this
          omega
        have same := bridge.distinctArcs ((beforeLast 0 first).trans (beforeLast slot second).symm)
        have impossible := congrArg Fin.val same
        simp [slot] at impossible
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · have same : a.castSucc = c.castSucc := starts.symm.trans predecessor
        exact bridge.river_ne_arc _ (riverRow.trans (same.trans lastRow.symm))
      · have arc := incomingSpokeFan_step (bridge.arcStep 0)
        rcases arc with ⟨_, x, y, xAt, yAt, order⟩ | ⟨b, _, _, hub⟩
        · have ax := Fin.castSucc_inj.mp (starts.symm.trans xAt)
          have cy : c = y := Fin.castSucc_inj.mp (predecessor.symm.trans yAt)
          rw [← ax, ← cy] at order
          rw [lastRow, riverRow] at earlier
          change c.val < a.val at earlier
          exact (Fin.lt_def.mpr earlier).not_gt order
        · exact Fin.castSucc_ne_last c (predecessor.symm.trans hub)

/-- A full-three-free reordering of subsets of the fan supports can
retain at most two incidences per spoke, plus two in total. -/
theorem incomingSpokeFan_full_reordering_mass_le {s : ℕ}
    (rows : Fin (s + 1) → List (Fin (s + 1))) (simple : ∀ i, (rows i).Nodup)
    (inside : ∀ i, (rows i).toFinset ⊆ (incomingSpokeFanRows s i).toFinset)
    (free : BridgeFree (BeforeIn rows) 3) : (∑ i, (rows i).length) ≤ 2 * s + 2 := by
  classical
  let center := Fin.last s
  let onCenter (i : Fin s) := i.castSucc ∈ rows center
  let intact (i : Fin s) := onCenter i ∧ i.castSucc ∈ rows i.castSucc ∧ center ∈ rows i.castSucc
  let active := Finset.univ.filter intact
  have activeSmall : active.card ≤ 2 := by
    by_contra! many
    have card : Fintype.card (Fin 3) ≤ Fintype.card ↥active := by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
    let tip (i : Fin 3) : Fin (s + 1) := ((e i).val : Fin s).castSucc
    have tipInj : Function.Injective tip := by
      intro i j h
      exact e.injective (Subtype.ext (Fin.castSucc_inj.mp h))
    have membership (i : Fin 3) := (Finset.mem_filter.mp (e i).property).2
    exact (not_full_three_of_three_spokes center center tip tip tipInj tipInj
      (fun i => Fin.castSucc_ne_last (e i).val) (fun i => Fin.castSucc_ne_last (e i).val)
      (fun i => (membership i).1) (fun i => (membership i).2)) free
  have centerMass : (rows center).length = ∑ i : Fin s, if onCenter i then 1 else 0 := by
    rw [Finset.sum_boole, ← List.toFinset_card_of_nodup (simple center)]
    symm
    apply Finset.card_bij (fun i _ => i.castSucc)
    · intro i hi
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ equal
      exact Fin.castSucc_inj.mp equal
    · intro y hy
      have old := inside center hy
      rw [incomingSpokeFan_last] at old
      obtain ⟨i, _, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp old)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp (eq.symm ▸ hy)⟩, eq⟩
  have spokeSet (i : Fin s) : (rows i.castSucc).toFinset ⊆ {i.castSucc, center} := by
    simpa [incomingSpokeFan_cast, center] using inside i.castSucc
  have spokeMass (i : Fin s) : (rows i.castSucc).length + (if onCenter i then 1 else 0) ≤
      2 + (if intact i then 1 else 0) := by
    have two : (rows i.castSucc).length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup (simple i.castSucc)]
      exact (Finset.card_le_card (spokeSet i)).trans (by simp [center, Fin.castSucc_ne_last])
    by_cases on : onCenter i
    · by_cases both : i.castSucc ∈ rows i.castSucc ∧ center ∈ rows i.castSucc
      · simp only [on, intact, both, and_self, ite_true]
        omega
      · have one : (rows i.castSucc).length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup (simple i.castSucc)]
          rw [not_and_or] at both
          have missingBound (x y : Fin (s + 1)) (missing : x ∉ rows i.castSucc)
              (subset : (rows i.castSucc).toFinset ⊆ {x, y}) :
              (rows i.castSucc).toFinset.card ≤ 1 := by
            apply (Finset.card_le_card (t := {y}) _).trans_eq (Finset.card_singleton y)
            intro z hz
            rcases Finset.mem_insert.mp (subset hz) with rfl | remaining
            · exact (missing (List.mem_toFinset.mp hz)).elim
            · exact remaining
          exact both.elim (fun missing => missingBound _ _ missing (spokeSet i))
            (fun missing => missingBound _ _ missing (by simpa [Finset.pair_comm] using spokeSet i))
        have notIntact : ¬ intact i := fun h => both h.2
        simp [on, notIntact]
        omega
    · have notIntact : ¬ intact i := fun h => on h.1
      simpa [on, notIntact] using two
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin s, (rows i.castSucc).length) + (rows center).length ≤ _
  rw [centerMass, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i : Fin s, (2 + if intact i then 1 else 0) :=
      Finset.sum_le_sum (fun i _ => spokeMass i)
    _ = 2 * s + active.card := by
      rw [Finset.sum_add_distrib, Finset.sum_boole]
      simp [active, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left activeSmall _

private def trimmedIncomingSpokeFan {s : ℕ} (first second : Fin s) :
    Fin (s + 1) → List (Fin (s + 1)) :=
  Fin.lastCases [first.castSucc, second.castSucc] (fun i =>
    if i = first then [Fin.last s, i.castSucc] else [i.castSucc, Fin.last s])

/-- When there are at least two spokes, the support-restricted upper
bound is attained by a witness excluding full bridges at every size. -/
theorem incomingSpokeFan_full_reordering_mass_attained {s : ℕ} (many : 2 ≤ s) :
    ∃ rows : Fin (s + 1) → List (Fin (s + 1)), (∀ i, (rows i).Nodup ∧ (rows i).length = 2) ∧
      Function.Injective rows ∧
      (∀ i, (rows i).toFinset ⊆ (incomingSpokeFanRows s i).toFinset) ∧
      (∀ k, BridgeFree (BeforeIn rows) k) ∧ (∑ i, (rows i).length) = 2 * s + 2 := by
  let first : Fin s := ⟨0, by omega⟩
  let second : Fin s := ⟨1, by omega⟩
  have apart : first ≠ second := by
    intro same
    have := congrArg Fin.val same
    simp [first, second] at this
  let rows := trimmedIncomingSpokeFan first second
  have centerShape : rows (Fin.last s) = [first.castSucc, second.castSucc] := by
    simp [rows, trimmedIncomingSpokeFan]
  have spokeShape (i : Fin s) : rows i.castSucc =
      if i = first then [Fin.last s, i.castSucc] else [i.castSucc, Fin.last s] := by
    simp [rows, trimmedIncomingSpokeFan]
  have centerApart : first.castSucc ≠ second.castSucc := fun h => apart (Fin.castSucc_inj.mp h)
  let tail := Equiv.swap first.castSucc (Fin.last s)
  have pair (i : Fin (s + 1)) : ∃ y, rows i = [tail i, y] := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · by_cases isFirst : a = first
      · subst a
        exact ⟨first.castSucc, by simp [tail, spokeShape]⟩
      · have noFirst : a.castSucc ≠ first.castSucc := fun h => isFirst (Fin.castSucc_inj.mp h)
        exact ⟨Fin.last s, by
          simp [tail, spokeShape, isFirst, Equiv.swap_apply_of_ne_of_ne noFirst (Fin.castSucc_ne_last a)]⟩
    · exact ⟨second.castSucc, by simp [centerShape, tail]⟩
  have uniqueTail {i x y : Fin (s + 1)} (step : BeforeIn rows i x y) : x = tail i := by
    obtain ⟨_, shape⟩ := pair i
    exact (listBefore_endpoints_of_pair shape step).1
  have length (i : Fin (s + 1)) : (rows i).length = 2 := by
    obtain ⟨_, shape⟩ := pair i
    simp [shape]
  refine ⟨rows, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun i => ⟨?_, length i⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · rw [spokeShape]
      split <;> simp [Fin.castSucc_ne_last a, (Fin.castSucc_ne_last a).symm]
    · simp [centerShape, centerApart]
  · intro i j same
    obtain ⟨_, left⟩ := pair i
    obtain ⟨_, right⟩ := pair j
    apply tail.injective
    simpa [left, right] using congrArg List.head? same
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · rw [spokeShape, incomingSpokeFan_cast]
      split <;> simp [Finset.pair_comm]
    · rw [centerShape, incomingSpokeFan_last]
      intro v hv
      simp only [List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hv
      rcases hv with rfl | rfl
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨first, by simp, rfl⟩)
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨second, by simp, rfl⟩)
  · intro k d _
    refine ⟨fun bridge => bridge.river_ne_arc 0 (tail.injective ?_)⟩
    exact (uniqueTail bridge.riverStep).symm.trans (uniqueTail (bridge.arcStep 0))
  · simp [length, Nat.mul_comm]
    omega

end OnlineReachabilityPreservers.SourceAudit
