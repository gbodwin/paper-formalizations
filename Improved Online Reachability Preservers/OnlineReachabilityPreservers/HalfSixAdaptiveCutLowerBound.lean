import OnlineReachabilityPreservers.FullThreeLiteralFeasibility
import OnlineReachabilityPreservers.HalfSixAdaptiveCutSelection

/-! A family of shared-terminal comparisons that requires many consecutive degree cuts. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Corner" g => Option (Fin g × Fin 4)

/-- First two groups contain the four incidences with the common terminal.
The third group contains the two comparisons away from the terminal. -/
private def pairedTerminalGadget (g : ℕ) (i : Fin (6*g)) : Fin g :=
  if early : i.val < 2*g then ⟨i.val/2, by omega⟩
  else if middle : i.val < 4*g then ⟨(i.val-2*g)/2, by omega⟩
  else ⟨(i.val-4*g)/2, by have fit := i.isLt; omega⟩

private def pairedTerminalCorner {g : ℕ} (i : Fin (6*g)) (slot : Fin 4) : Corner g :=
  some (pairedTerminalGadget g i, slot)

/-- Each gadget has a transitive triangle and a directed cycle
that meet at the common terminal. The other four corners are
specific to that gadget. -/
def pairedTerminalRows {g : ℕ} (i : Fin (6*g)) : List (Corner g) :=
  if i.val < 2*g then
    if i.val % 2 = 0 then [pairedTerminalCorner i 3, none] else [pairedTerminalCorner i 0, none]
  else if i.val < 4*g then
    if i.val % 2 = 0 then [pairedTerminalCorner i 1, none] else [none, pairedTerminalCorner i 2]
  else
    if i.val % 2 = 0 then [pairedTerminalCorner i 0, pairedTerminalCorner i 1]
    else [pairedTerminalCorner i 2, pairedTerminalCorner i 3]

theorem pairedTerminalRows_length {g : ℕ} (i : Fin (6*g)) :
    (pairedTerminalRows i).length = 2 := by
  unfold pairedTerminalRows
  split <;> (try split) <;> (try split) <;> rfl

theorem pairedTerminalRows_mass (g : ℕ) : (∑ i, (pairedTerminalRows (g := g) i).length) = 12*g := by
  simp [pairedTerminalRows_length]
  omega

theorem pairedTerminalRows_simple {g : ℕ} (i : Fin (6*g)) :
    (pairedTerminalRows i).Nodup := by
  unfold pairedTerminalRows pairedTerminalCorner
  split <;> (try split) <;> (try split) <;> simp

theorem mem_pairedTerminalRows_terminal {g : ℕ} (i : Fin (6*g)) :
    none ∈ pairedTerminalRows i ↔ i.val < 4*g := by
  unfold pairedTerminalRows pairedTerminalCorner
  split
  · rename_i early
    have fit : i.val < 4*g := by omega
    split <;> simp [fit]
  · split <;> split <;> simp_all

private def pairedTerminalIndex {g : ℕ} (segment : Fin 3) (j : Fin g) (side : Fin 2) :
    Fin (6*g) := ⟨segment.val*(2*g)+2*j.val+side.val, by
  have fit := j.isLt
  have bit := side.isLt
  fin_cases segment <;> simp <;> omega⟩

private theorem pairedTerminalIndex_gadget {g : ℕ} (segment : Fin 3) (j : Fin g) (side : Fin 2) :
    pairedTerminalGadget g (pairedTerminalIndex segment j side) = j := by
  have fit := j.isLt
  have bit := side.isLt
  apply Fin.ext
  fin_cases segment <;> unfold pairedTerminalGadget pairedTerminalIndex <;> simp
  all_goals split <;> (try split) <;> first | omega | (simp only; omega)

private theorem pairedTerminal_occurrences {g : ℕ} :
    occurrences (fun i => (pairedTerminalRows (g := g) i).toFinset) none =
      univ.filter (fun i : Fin (6*g) => i.val < 4*g) := by
  ext i
  simp only [mem_occurrences, List.mem_toFinset, mem_pairedTerminalRows_terminal, mem_filter,
    mem_univ, true_and]

theorem pairedTerminal_degree {g : ℕ} :
    (occurrences (fun i => (pairedTerminalRows (g := g) i).toFinset) none).card = 4*g := by
  rw [pairedTerminal_occurrences]
  by_cases positive : 0 < g
  · let bound : Fin (6*g) := ⟨4*g, by omega⟩
    have same : (univ.filter (fun i : Fin (6*g) => i.val < 4*g)) = Iio bound := by
      ext i
      simp [bound, Fin.lt_def]
    rw [same, Fin.card_Iio]
  · have zero : g = 0 := by omega
    subst g
    decide +kernel

theorem pairedTerminal_rank {g : ℕ} (i : Fin (6*g)) (early : i.val ≤ 4*g) :
    listVertexArrivalRank pairedTerminalRows i none = i.val := by
  unfold listVertexArrivalRank
  rw [pairedTerminal_occurrences]
  have eq : predecessors (univ.filter (fun j : Fin (6*g) => j.val < 4*g)) i = Iio i := by
    ext j
    simp only [predecessors, mem_filter, mem_univ, true_and, mem_Iio]
    exact ⟨And.right, fun before => ⟨(Fin.lt_def.mp before).trans_le early, before⟩⟩
  rw [eq, Fin.card_Iio]


private def pairedTerminalExpected {g : ℕ} (segment : Fin 3) (j : Fin g) (side : Fin 2) :
    List (Corner g) :=
  if segment = 0 then
    if side = 0 then [some (j,3),none] else [some (j,0),none]
  else if segment = 1 then
    if side = 0 then [some (j,1),none] else [none,some (j,2)]
  else
    if side = 0 then [some (j,0),some (j,1)] else [some (j,2),some (j,3)]

private theorem pairedTerminalRows_shape {g : ℕ} (segment : Fin 3) (j : Fin g) (side : Fin 2) :
    pairedTerminalRows (pairedTerminalIndex segment j side) = pairedTerminalExpected segment j side := by
  have h := j.isLt
  have bit := side.isLt
  have parity : (pairedTerminalIndex segment j side).val % 2 = side.val := by
    fin_cases segment <;> simp [pairedTerminalIndex] <;> omega
  have early : (pairedTerminalIndex segment j side).val < 2*g ↔ segment = 0 := by
    fin_cases segment <;> simp [pairedTerminalIndex] <;> omega
  have middle : (pairedTerminalIndex segment j side).val < 4*g ↔ segment < 2 := by
    fin_cases segment <;> simp [pairedTerminalIndex] <;> omega
  unfold pairedTerminalRows pairedTerminalExpected pairedTerminalCorner
  simp only [pairedTerminalIndex_gadget, early, middle, parity]
  fin_cases segment <;> fin_cases side <;> simp

private theorem pairedTerminalIndex_surjective {g : ℕ} (i : Fin (6*g)) :
    ∃ segment j side, pairedTerminalIndex segment j side = i := by
  let side : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have fit := i.isLt
  by_cases early : i.val < 2*g
  · refine ⟨0, ⟨i.val/2, by omega⟩, side, Fin.ext ?_⟩
    simp only [pairedTerminalIndex, Fin.val_mk]
    change (0 : ℕ)*(2*g)+2*(i.val/2)+i.val%2 = i.val
    omega
  by_cases middle : i.val < 4*g
  · refine ⟨1, ⟨(i.val-2*g)/2, by omega⟩, side, Fin.ext ?_⟩
    change (1 : ℕ)*(2*g)+2*((i.val-2*g)/2)+i.val%2 = i.val
    omega
  · refine ⟨2, ⟨(i.val-4*g)/2, by omega⟩, side, Fin.ext ?_⟩
    change (2 : ℕ)*(2*g)+2*((i.val-4*g)/2)+i.val%2 = i.val
    omega

private theorem pairedTerminal_pair_step {g : ℕ} {i : Fin (6*g)} {x y : Corner g}
    (row : pairedTerminalRows i = [x,y]) (apart : x ≠ y) :
    BeforeIn pairedTerminalRows i x y := by
  simp [BeforeIn, row, apart, Ne.symm apart]


private def pairedTerminalTriangle {g : ℕ} (j : Fin g) :
    Bridge (BeforeIn (pairedTerminalRows (g := g))) 1 where
  vertex := ![some (j,0), some (j,1), none]
  arc := ![pairedTerminalIndex 2 j 0, pairedTerminalIndex 1 j 0]
  river := pairedTerminalIndex 0 j 1
  distinctVertices := by
    intro i h eq
    fin_cases i <;> fin_cases h <;> simp_all
  distinctArcs := by
    intro i h eq
    have size := j.isLt
    have same := congrArg Fin.val eq
    fin_cases i <;> fin_cases h <;> simp [pairedTerminalIndex] at same ⊢ <;> omega
  river_ne_arc := by
    intro i eq
    have size := j.isLt
    have same := congrArg Fin.val eq
    fin_cases i <;> simp [pairedTerminalIndex] at same <;> omega
  riverStep := pairedTerminal_pair_step (by
    simpa [pairedTerminalExpected] using pairedTerminalRows_shape 0 j 1) (by simp)
  arcStep i := by
    fin_cases i
    · apply pairedTerminal_pair_step (by
        simpa [pairedTerminalExpected] using pairedTerminalRows_shape 2 j 0)
      simp
    · apply pairedTerminal_pair_step (by
        simpa [pairedTerminalExpected] using pairedTerminalRows_shape 1 j 0)
      simp

private def pairedTerminalPattern {g : ℕ} (j : Fin g) :
    HalfSixTerminalPattern (pairedTerminalRows (g := g)) none where
  triangle := pairedTerminalTriangle j
  terminal := rfl
  cycle := ![pairedTerminalIndex 1 j 1, pairedTerminalIndex 2 j 1, pairedTerminalIndex 0 j 0]
  distinctCycleRows := by
    intro i h eq
    have size := j.isLt
    have same := congrArg Fin.val eq
    fin_cases i <;> fin_cases h <;> simp [pairedTerminalIndex] at same ⊢ <;> omega
  river_ne_cycle := by
    intro i eq
    have size := j.isLt
    have same := congrArg Fin.val eq
    fin_cases i <;> simp [pairedTerminalTriangle, pairedTerminalIndex] at same <;> omega
  arc_ne_cycle := by
    intro i h eq
    have size := j.isLt
    have same := congrArg Fin.val eq
    fin_cases i <;> fin_cases h <;> simp [pairedTerminalTriangle, pairedTerminalIndex] at same <;> omega
  firstCorner := some (j,2)
  secondCorner := some (j,3)
  outStep := pairedTerminal_pair_step (by
    simpa [pairedTerminalExpected] using pairedTerminalRows_shape 1 j 1) (by simp)
  middleStep := pairedTerminal_pair_step (by
    simpa [pairedTerminalExpected] using pairedTerminalRows_shape 2 j 1) (by simp)
  inStep := pairedTerminal_pair_step (by
    simpa [pairedTerminalExpected] using pairedTerminalRows_shape 0 j 0) (by simp)
  earlier := by simp [pairedTerminalTriangle, pairedTerminalIndex, Fin.lt_def]


private theorem pairedTerminal_source0 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i (some (j,0)) y) :
    (i = pairedTerminalIndex 0 j 1 ∧ y = none) ∨
      (i = pairedTerminalIndex 2 j 0 ∧ y = some (j,1)) := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all

private theorem pairedTerminal_source1 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i (some (j,1)) y) :
    i = pairedTerminalIndex 1 j 0 ∧ y = none := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all

private theorem pairedTerminal_source2 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i (some (j,2)) y) :
    i = pairedTerminalIndex 2 j 1 ∧ y = some (j,3) := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all

private theorem pairedTerminal_source3 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i (some (j,3)) y) :
    i = pairedTerminalIndex 0 j 0 ∧ y = none := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all

private theorem pairedTerminal_target1 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i y (some (j,1))) :
    i = pairedTerminalIndex 2 j 0 := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all

private theorem pairedTerminal_target2 {g : ℕ} {i : Fin (6*g)} {j : Fin g} {y : Corner g}
    (step : BeforeIn pairedTerminalRows i y (some (j,2))) :
    i = pairedTerminalIndex 1 j 1 := by
  obtain ⟨segment, gadget, side, rfl⟩ := pairedTerminalIndex_surjective i
  have row := pairedTerminalRows_shape segment gadget side
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals obtain ⟨left,right⟩ := listBefore_endpoints_of_pair row step
  all_goals simp_all


private theorem pairedTerminal_triangle_not_earlier {g k : ℕ} {j : Fin g}
    (b : Bridge (BeforeIn (pairedTerminalRows (g := g))) k)
    (river : b.river = pairedTerminalIndex 0 j 1)
    (start : b.vertex 0 = some (j,0))
    (finish : b.vertex (Fin.last (k+1)) = none)
    (earlier : b.arc (Fin.last k) < b.river) : False := by
  have first := b.arcStep 0
  change BeforeIn pairedTerminalRows (b.arc 0) (b.vertex 0) (b.vertex (0 : Fin (k+1)).succ) at first
  rw [start] at first
  rcases pairedTerminal_source0 first with ⟨same,_⟩ | ⟨_,next⟩
  · exact b.river_ne_arc 0 (river.trans same.symm)
  cases k with
  | zero =>
    have absent : some (j, (1 : Fin 4)) ≠ (none : Corner g) := by simp
    exact absent (next.symm.trans finish)
  | succ k =>
    let second : Fin (k+1+1) := ⟨1, by omega⟩
    have nextIndex : (0 : Fin (k+1+1)).succ = second.castSucc := rfl
    have step := b.arcStep second
    rw [← nextIndex, next] at step
    obtain ⟨same, terminal⟩ := pairedTerminal_source1 step
    have isLast := b.distinctVertices (terminal.trans finish.symm)
    have arcIsLast : second = Fin.last (k+1) := by
      have values := congrArg Fin.val isLast
      apply Fin.ext
      change (1 : ℕ)+1 = k+1+1 at values
      change (1 : ℕ) = k+1
      omega
    rw [← arcIsLast, same, river] at earlier
    change (1 : ℕ)*(2*g)+2*j.val+0 < 0*(2*g)+2*j.val+1 at earlier
    have fit := j.isLt
    omega

/-- The only possible simple detour is the transitive triangle in one
gadget. Its last arc arrives after its river. -/
theorem pairedTerminalRows_halfFree (g k : ℕ) :
    HalfBridgeFree (BeforeIn (pairedTerminalRows (g := g))) k := by
  intro d _ b early
  obtain ⟨segment, j, side, river⟩ := pairedTerminalIndex_surjective b.river
  have row := pairedTerminalRows_shape segment j side
  have first := b.arcStep 0
  change BeforeIn pairedTerminalRows (b.arc 0) (b.vertex 0) (b.vertex (0 : Fin (d+1)).succ) at first
  have last := b.arcStep (Fin.last d)
  simp only [Fin.succ_last] at last
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at row
  all_goals have rowAt := (congrArg (pairedTerminalRows (g := g)) river).symm.trans row
  all_goals obtain ⟨start,finish⟩ := listBefore_endpoints_of_pair rowAt b.riverStep
  · rw [start] at first
    exact b.river_ne_arc 0 (river.symm.trans (pairedTerminal_source3 first).1.symm)
  · exact pairedTerminal_triangle_not_earlier b river.symm start finish early
  · rw [start] at first
    exact b.river_ne_arc 0 (river.symm.trans (pairedTerminal_source1 first).1.symm)
  · rw [finish] at last
    exact b.river_ne_arc (Fin.last d) (river.symm.trans (pairedTerminal_target2 last).symm)
  · rw [finish] at last
    exact b.river_ne_arc (Fin.last d) (river.symm.trans (pairedTerminal_target1 last).symm)
  · rw [start] at first
    exact b.river_ne_arc 0 (river.symm.trans (pairedTerminal_source2 first).1.symm)


private def pairedTerminalCornerCode {g : ℕ} : (Corner g) → ℕ
  | none => 16
  | some (_,slot) => 2^slot.val

private def pairedTerminalRowCode (segment : Fin 3) (side : Fin 2) : ℕ :=
  ((pairedTerminalExpected segment (0 : Fin 1) side).map pairedTerminalCornerCode).sum

private theorem pairedTerminalRowCode_inj (a b : Fin 3) (c d : Fin 2)
    (eq : pairedTerminalRowCode a c = pairedTerminalRowCode b d) : a = b ∧ c = d := by
  revert a b c d
  decide +kernel

private theorem pairedTerminalExpected_code {g : ℕ} (segment : Fin 3) (j : Fin g)
    (side : Fin 2) {x y : Corner g} (hx : x ∈ pairedTerminalExpected segment j side)
    (hy : y ∈ pairedTerminalExpected segment j side) (apart : x ≠ y) :
    pairedTerminalRowCode segment side = pairedTerminalCornerCode x + pairedTerminalCornerCode y := by
  fin_cases segment <;> fin_cases side
  all_goals simp [pairedTerminalExpected] at hx hy
  all_goals rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | exact (apart rfl).elim | rfl

private theorem pairedTerminalExpected_gadget {g : ℕ} (segment : Fin 3) (j : Fin g)
    (side : Fin 2) {other : Fin g} {corner : Fin 4}
    (on : some (other,corner) ∈ pairedTerminalExpected segment j side) : other = j := by
  fin_cases segment <;> fin_cases side <;> simp [pairedTerminalExpected] at on
  all_goals first | exact on.1 | exact on.elim And.left And.left

/-- Any two distinct rows have at most one common vertex. -/
theorem pairedTerminalRows_unique {g : ℕ} {i j : Fin (6*g)} {x y : Corner g} (different : i ≠ j)
    (xi : x ∈ pairedTerminalRows i) (xj : x ∈ pairedTerminalRows j)
    (yi : y ∈ pairedTerminalRows i) (yj : y ∈ pairedTerminalRows j) : x = y := by
  by_contra apart
  obtain ⟨a,u,c,rfl⟩ := pairedTerminalIndex_surjective i
  obtain ⟨b,v,d,rfl⟩ := pairedTerminalIndex_surjective j
  rw [pairedTerminalRows_shape] at xi yi xj yj
  have left := pairedTerminalExpected_code a u c xi yi apart
  have right := pairedTerminalExpected_code b v d xj yj apart
  obtain ⟨rfl,rfl⟩ := pairedTerminalRowCode_inj _ _ _ _ (left.trans right.symm)
  have gadget : u = v := by
    cases x with
    | some x =>
      exact (pairedTerminalExpected_gadget a u c xi).symm.trans
        (pairedTerminalExpected_gadget a v c xj)
    | none =>
      cases y with
      | none => exact (apart rfl).elim
      | some y =>
        exact (pairedTerminalExpected_gadget a u c yi).symm.trans
          (pairedTerminalExpected_gadget a v c yj)
  exact different (congrArg (fun j => pairedTerminalIndex a j c) gadget)

/-- When distinct pairs of singleton join intervals surround long middle
intervals, spacing requires a seed in each pair. -/
private theorem seed_card_ge_gadget_count {g D : ℕ} (wide : D + 1 ≤ 2*g)
    (seed allowed : Finset ℕ)
    (covers : ∀ r, r + D < 4*g → ¬Disjoint allowed (Ioc r (r + D)))
    (safe : ∀ j : Fin g,
      ¬Disjoint seed (Ioc (2*j.val) (2*j.val+1)) ∨
      ¬Disjoint seed (Ioc (2*g+2*j.val) (2*g+2*j.val+1)) ∨
      Disjoint allowed (Ioc (2*j.val+1) (2*g+2*j.val))) :
    g ≤ seed.card := by
  have choices (j : Fin g) : 2*j.val+1 ∈ seed ∨ 2*g+2*j.val+1 ∈ seed := by
    have upper : j.val < g := j.isLt
    have interval : Ioc (2*j.val+1) (2*j.val+1+D) ⊆ Ioc (2*j.val+1) (2*g+2*j.val) := by
      intro t on
      obtain ⟨lt, le⟩ := mem_Ioc.mp on
      exact mem_Ioc.mpr ⟨lt, by omega⟩
    rcases safe j with first | last | keeps
    · obtain ⟨t, on, within⟩ := not_disjoint_iff.mp first
      obtain ⟨lower, upper⟩ := mem_Ioc.mp within
      exact Or.inl (show t = 2*j.val+1 by omega ▸ on)
    · obtain ⟨t, on, within⟩ := not_disjoint_iff.mp last
      obtain ⟨lower, upper⟩ := mem_Ioc.mp within
      exact Or.inr (show t = 2*g+2*j.val+1 by omega ▸ on)
    · exact (covers (2*j.val+1) (by omega) (keeps.mono_right interval)).elim
  let position (j : Fin g) := if 2*j.val+1 ∈ seed then 2*j.val+1 else 2*g+2*j.val+1
  have maps (j : Fin g) : position j ∈ seed := by
    unfold position
    split
    · assumption
    · rename_i notFirst
      exact (choices j).resolve_left notFirst
  have inj : Function.Injective position := by
    intro i j same
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    unfold position at same
    split at same <;> split at same <;> omega
  simpa using (show (univ : Finset (Fin g)).card ≤ seed.card from
    card_le_card_of_injOn position (fun j _ => maps j) inj.injOn)


/-- At width at most `2g-1`, the terminal of degree `4g` needs at
least `g` seeds for the seed-and-allowed-positions certificate. -/
theorem pairedTerminalRows_seed_lower_bound {g D : ℕ} (wide : D + 1 ≤ 2*g)
    (seed allowed : (Corner g) → Finset ℕ)
    (covers : ∀ v r, r + D < (occurrences (fun i => (pairedTerminalRows (g := g) i).toFinset) v).card →
        ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe pairedTerminalRows seed allowed) :
    g ≤ (seed none).card := by
  apply seed_card_ge_gadget_count wide (seed none) (allowed none)
  · intro r fit
    apply covers
    rwa [pairedTerminal_degree]
  intro j
  have upper := j.isLt
  have backward : (pairedTerminalPattern j).cycle 2 < (pairedTerminalPattern j).cycle 0 := by
    simp [pairedTerminalPattern, pairedTerminalIndex, Fin.lt_def]
  have guard := safe none (pairedTerminalPattern j) backward
  have pos00 := pairedTerminal_rank (pairedTerminalIndex 0 j 0)
    (by simp [pairedTerminalIndex]; omega)
  have pos01 := pairedTerminal_rank (pairedTerminalIndex 0 j 1)
    (by simp [pairedTerminalIndex]; omega)
  have pos10 := pairedTerminal_rank (pairedTerminalIndex 1 j 0)
    (by simp [pairedTerminalIndex]; omega)
  have pos11 := pairedTerminal_rank (pairedTerminalIndex 1 j 1)
    (by simp [pairedTerminalIndex]; omega)
  have ordered : 2*g+2*j.val ≤ 2*g+2*j.val+1 := Nat.le_succ _
  change ¬Disjoint (seed none) (Ioc
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 0 j 0) none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 0 j 1) none)) ∨
    ¬Disjoint (seed none) (Ioc
      (min (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 0) none)
        (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 1) none))
      (max (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 0) none)
        (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 1) none))) ∨
    Disjoint (allowed none) (Ioc
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 0 j 1) none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 0) none)) at guard
  rw [pos00,pos01,pos10,pos11] at guard
  simpa [pairedTerminalIndex, min_eq_left ordered, max_eq_right ordered] using guard


/-- If terminal joins persist across a cut between the river and final
prefix arc, the four uncut outside corners complete a forbidden bridge. -/
private theorem pairedTerminalRows_split_creates_bridge {g : ℕ} (j : Fin g)
    (cuts : (Corner g) → Finset ℕ)
    (uncut : ∀ c, cuts (some (j,c)) = ∅)
    (early : Disjoint (cuts none) (Ioc (2*j.val) (2*j.val+1)))
    (late : Disjoint (cuts none) (Ioc (2*g+2*j.val) (2*g+2*j.val+1)))
    (middle : ¬Disjoint (cuts none) (Ioc (2*j.val+1) (2*g+2*j.val))) :
    ¬HalfBridgeFree (BeforeIn (cutListVertexPaths pairedTerminalRows cuts)) 6 := by
  let label := degreeBlockAt (cuts none)
  let earlyCopy : (Corner g) × ℕ := (none, label (2*j.val+1))
  let lateCopy : (Corner g) × ℕ := (none, label (2*g+2*j.val))
  have fit := j.isLt
  have earlyEq := (degreeBlockAt_eq_iff (Nat.le_succ _)).mpr early
  have lateEq := (degreeBlockAt_eq_iff (Nat.le_succ _)).mpr late
  have split : label (2*g+2*j.val) ≠ label (2*j.val+1) := fun eq =>
    middle ((degreeBlockAt_eq_iff (by omega)).mp eq.symm)
  let vertex : Fin 6 → (Corner g) × ℕ :=
    ![(some (j,0),0),(some (j,1),0),lateCopy,(some (j,2),0),(some (j,3),0),earlyCopy]
  let arc : Fin 5 → Fin (6*g) :=
    ![pairedTerminalIndex 2 j 0,pairedTerminalIndex 1 j 0,pairedTerminalIndex 1 j 1,
      pairedTerminalIndex 2 j 1,pairedTerminalIndex 0 j 0]
  have distinctVertices : Function.Injective vertex := by
    intro i h eq
    fin_cases i <;> fin_cases h <;>
      simp [vertex, earlyCopy, lateCopy, label, split, Ne.symm split] at eq ⊢
  have distinctArcs : Function.Injective arc := by
    intro i h eq
    have same := congrArg Fin.val eq
    fin_cases i <;> fin_cases h <;> simp [arc, pairedTerminalIndex] at same ⊢ <;> omega
  have river_ne_arc (i : Fin 5) : pairedTerminalIndex 0 j 1 ≠ arc i := by
    intro eq
    have same := congrArg Fin.val eq
    fin_cases i <;> simp [arc, pairedTerminalIndex] at same <;> omega
  have rankOf (i : Fin (6*g)) (within : i.val < 4*g) :
      degreeBlockAt (cuts none) (listVertexArrivalRank pairedTerminalRows i none) = label i.val := by
    rw [pairedTerminal_rank i within.le]
  have h00 : degreeBlockAt (cuts none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 0 j 0) none) = label (2*j.val) := by
    rw [rankOf _ (by simp [pairedTerminalIndex]; omega)]
    simp [pairedTerminalIndex]
  have h01 : degreeBlockAt (cuts none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 0 j 1) none) = label (2*j.val+1) := by
    rw [rankOf _ (by simp [pairedTerminalIndex]; omega)]
    simp [pairedTerminalIndex]
  have h10 : degreeBlockAt (cuts none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 0) none) = label (2*g+2*j.val) := by
    rw [rankOf _ (by simp [pairedTerminalIndex]; omega)]
    simp [pairedTerminalIndex]
  have h11 : degreeBlockAt (cuts none)
      (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex 1 j 1) none) = label (2*g+2*j.val+1) := by
    rw [rankOf _ (by simp [pairedTerminalIndex]; omega)]
    simp [pairedTerminalIndex]
  have zero (i : Fin (6*g)) (c : Fin 4) :
      degreeBlockAt (cuts (some (j,c))) (listVertexArrivalRank pairedTerminalRows i (some (j,c))) = 0 := by
    simp [uncut, degreeBlockAt]
  have rows (s : Fin 3) (b : Fin 2) :
      cutListVertexPaths pairedTerminalRows cuts (pairedTerminalIndex s j b) =
        (pairedTerminalExpected s j b).map (fun u =>
          (u, degreeBlockAt (cuts u) (listVertexArrivalRank pairedTerminalRows (pairedTerminalIndex s j b) u))) := by
    unfold cutListVertexPaths rankedListVertexPaths
    rw [pairedTerminalRows_shape]
  let witness : Bridge (BeforeIn (cutListVertexPaths pairedTerminalRows cuts)) 4 := by
    refine ⟨vertex,arc,pairedTerminalIndex 0 j 1,distinctVertices,distinctArcs,river_ne_arc,?_,?_⟩
    · have row := rows 0 1
      simp [pairedTerminalExpected, zero, h01] at row
      simp [BeforeIn, vertex, earlyCopy, row, label]
    · intro i
      fin_cases i
      · have row := rows 2 0
        simp [pairedTerminalExpected, zero] at row
        simp [BeforeIn, vertex, arc, row]
      · have row := rows 1 0
        simp [pairedTerminalExpected, zero, h10] at row
        simp [BeforeIn, vertex, arc, lateCopy, row, label]
      · have row := rows 1 1
        simp [pairedTerminalExpected, zero, h11, label, ← lateEq] at row
        simp [BeforeIn, vertex, arc, lateCopy, row, label]
      · have row := rows 2 1
        simp [pairedTerminalExpected, zero] at row
        simp [BeforeIn, vertex, arc, row]
      · have row := rows 0 0
        simp [pairedTerminalExpected, zero, h00, label, earlyEq] at row
        simp [BeforeIn, vertex, arc, earlyCopy, row, label]
  intro free
  exact free (by decide) witness (by simp [witness,arc,pairedTerminalIndex,Fin.lt_def])


private theorem pairedTerminalRows_spacing_of_degree_cap {g D : ℕ}
    (cuts : (Corner g) → Finset ℕ)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (pairedTerminalRows (g := g))
      cuts i).toFinset) w).card ≤ D) (r : ℕ) (fit : r+D < 4*g) :
    ¬Disjoint (cuts none) (Ioc r (r+D)) := by
  intro noCut
  let low : Fin (6*g) := ⟨r,by omega⟩
  let high : Fin (6*g) := ⟨r+D,by omega⟩
  let copy : (Corner g) × ℕ := (none, degreeBlockAt (cuts none) r)
  let lifted := occurrences (fun i => (cutListVertexPaths pairedTerminalRows cuts i).toFinset) copy
  have fits : Icc low high ⊆ lifted := by
    intro i on
    obtain ⟨left,right⟩ := mem_Icc.mp on
    have first : r ≤ i.val := left
    have last : i.val ≤ r+D := right
    have occupied : none ∈ pairedTerminalRows i :=
      (mem_pairedTerminalRows_terminal i).mpr (last.trans_lt fit)
    have below : Ioc r i.val ⊆ Ioc r (r+D) := by
      intro t ht
      obtain ⟨gt,le⟩ := mem_Ioc.mp ht
      exact mem_Ioc.mpr ⟨gt,le.trans last⟩
    have same := (degreeBlockAt_eq_iff first).mpr (noCut.mono_right below)
    apply mem_occurrences.mpr
    apply List.mem_toFinset.mpr
    apply mem_rankedListVertexPaths.mpr
    exact ⟨occupied, by rw [pairedTerminal_rank i (last.trans_lt fit).le]; exact same.symm⟩
  have size : (Icc low high).card = D+1 := by
    rw [Fin.card_Icc]
    change r+D+1-r = D+1
    omega
  exact (by omega : ¬D+1 ≤ D) (size ▸ (card_le_card fits).trans (capped copy))

/-- Even with an arbitrary consecutive partition of the shared
terminal, leaving the other vertices uncut requires at least one
boundary per gadget to attain the width and preserve half-six exclusion. -/
theorem pairedTerminalRows_actual_cut_lower_bound {g D : ℕ} (wide : D + 1 ≤ 2*g)
    (cuts : (Corner g) → Finset ℕ) (uncut : ∀ u c, cuts (some (u,c)) = ∅)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (pairedTerminalRows (g := g))
      cuts i).toFinset) w).card ≤ D)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths pairedTerminalRows cuts)) 6) :
    g ≤ (cuts none).card := by
  apply seed_card_ge_gadget_count wide (cuts none) (cuts none)
    (pairedTerminalRows_spacing_of_degree_cap cuts capped)
  intro j
  by_contra! fail
  exact pairedTerminalRows_split_creates_bridge j cuts (uncut j) fail.1 fail.2.1 fail.2.2 free


/-- Allowing cuts at the outside corners still costs at least one
boundary per gadget across the full vertex set. -/
theorem pairedTerminalRows_total_cut_lower_bound {g D : ℕ} (wide : D + 1 ≤ 2*g)
    (cuts : (Corner g) → Finset ℕ)
    (capped : ∀ w, (occurrences (fun i => (cutListVertexPaths (pairedTerminalRows (g := g))
      cuts i).toFinset) w).card ≤ D)
    (free : HalfBridgeFree (BeforeIn (cutListVertexPaths pairedTerminalRows cuts)) 6) :
    g ≤ ∑ v, (cuts v).card := by
  classical
  let cutLocations : Finset ((Corner g) × ℕ) :=
    univ.biUnion (fun v => (cuts v).image fun t => (v,t))
  have mustCut (j : Fin g) : ∃ pair ∈ cutLocations,
      (pair.1 = none ∧ (pair.2 = 2*j.val+1 ∨ pair.2 = 2*g+2*j.val+1)) ∨
        ∃ c : Fin 4, pair.1 = some (j,c) := by
    have member {v : Corner g} {t : ℕ} (on : t ∈ cuts v) : (v,t) ∈ cutLocations :=
      mem_biUnion.mpr ⟨v, mem_univ _, mem_image.mpr ⟨t,on,rfl⟩⟩
    by_cases early : 2*j.val+1 ∈ cuts none
    · exact ⟨(none,2*j.val+1), member early, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    by_cases late : 2*g+2*j.val+1 ∈ cuts none
    · exact ⟨(none,2*g+2*j.val+1), member late, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    by_cases splitOutside : ∃ c : Fin 4, (cuts (some (j,c))).Nonempty
    · obtain ⟨c,t,on⟩ := splitOutside
      exact ⟨(some (j,c),t), member on, Or.inr ⟨c,rfl⟩⟩
    have untouched (c : Fin 4) : cuts (some (j,c)) = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun on => splitOutside ⟨c,on⟩)
    have inOrder := j.isLt
    have first : Disjoint (cuts none) (Ioc (2*j.val) (2*j.val+1)) := by simpa using early
    have last : Disjoint (cuts none) (Ioc (2*g+2*j.val) (2*g+2*j.val+1)) := by simpa using late
    have further : ¬Disjoint (cuts none) (Ioc (2*j.val+1) (2*g+2*j.val)) := by
      intro same
      apply pairedTerminalRows_spacing_of_degree_cap cuts capped (2*j.val+1) (by omega)
      apply same.mono_right
      intro t on
      obtain ⟨lo,hi⟩ := mem_Ioc.mp on
      exact mem_Ioc.mpr ⟨lo, by omega⟩
    exact (pairedTerminalRows_split_creates_bridge j cuts untouched first last further free).elim
  choose point on caseOf using mustCut
  have inj : Function.Injective point := by
    intro i j same
    have left := caseOf i
    rw [same] at left
    rcases left with ⟨left, li⟩ | ⟨a,left⟩ <;>
      rcases caseOf j with ⟨right, lj⟩ | ⟨b,right⟩
    · have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      rcases li with li | li <;> rcases lj with lj | lj <;> omega
    · rw [left] at right
      simp at right
    · rw [right] at left
      simp at left
    · have label := left.symm.trans right
      simp only [Option.some.injEq, Prod.mk.injEq] at label
      exact label.1
  have lower : (univ : Finset (Fin g)).card ≤ cutLocations.card :=
    card_le_card_of_injOn point (fun j _ => on j) inj.injOn
  have total : cutLocations.card ≤ ∑ v, (cuts v).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  simpa using lower.trans total

end OnlineReachabilityPreservers.SourceAudit
