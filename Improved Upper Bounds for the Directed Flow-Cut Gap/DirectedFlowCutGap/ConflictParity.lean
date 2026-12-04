import DirectedFlowCutGap.EdgeFactorSearchDomain

/-! Decide two-colorability of a finite list of pair constraints by one
closure on doubled parity states. Reaching the opposite copy of a vertex
in its component is exactly what makes the constraints inconsistent. -/
namespace DirectedFlowCutGap.ConflictParity

open BinaryFractionalWalkOracle (Adjacency graph)

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev State (n : ℕ) := Fin (n * 2)

private def index {n : ℕ} (u : Fin n) (bit : Fin 2) : State n := finProdFinEquiv (u,bit)
private def decode {n : ℕ} (s : State n) : Fin n × Fin 2 := finProdFinEquiv.symm s

@[simp] private theorem decode_index {n : ℕ} (u : Fin n) (bit : Fin 2) :
    decode (index u bit) = (u,bit) := finProdFinEquiv.symm_apply_apply _

private def parityAdjacency {n : ℕ} (pairs : Finset (Pair n)) : Adjacency (n * 2) :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (
    (decode s).2 ≠ (decode t).2 ∧
    (((decode s).1,(decode t).1) ∈ pairs ∨ ((decode t).1,(decode s).1) ∈ pairs))

private theorem parityAdjacency_iff {n : ℕ} (pairs : Finset (Pair n)) (s t : State n) :
    (graph (parityAdjacency pairs)).Adj s t ↔
      (decode s).2 ≠ (decode t).2 ∧
        (((decode s).1,(decode t).1) ∈ pairs ∨ ((decode t).1,(decode s).1) ∈ pairs) := by
  change (parityAdjacency pairs)[s.val][t.val] = true ↔ _
  simp [parityAdjacency]

private def closed {n : ℕ} (pairs : Finset (Pair n)) : Finset (Pair (n * 2)) :=
  (EdgeFactorSearchDomain.reachablePairs (parityAdjacency pairs)).toFinset

private def reach {m : ℕ} (table : Finset (Pair m)) (s t : Fin m) : Bool :=
  decide (s = t ∨ (s,t) ∈ table)

private theorem reach_iff {n : ℕ} (pairs : Finset (Pair n)) (s t : State n) :
    reach (closed pairs) s t = true ↔ Nonempty (DirectedWalk (graph (parityAdjacency pairs)) s t) := by
  constructor
  · intro result
    have related : s = t ∨ (s,t) ∈ closed pairs := of_decide_eq_true result
    rcases related with rfl | member
    · exact ⟨.refl _⟩
    · have inList : (s,t) ∈ EdgeFactorSearchDomain.reachablePairs (parityAdjacency pairs) :=
        List.mem_toFinset.mp member
      exact nonempty_simplePath_iff_directedWalk.mp ((EdgeFactorSearchDomain.mem_reachablePairs _ _).mp inList).2
  · intro path
    apply decide_eq_true
    by_cases equal : s = t
    · exact Or.inl equal
    · apply Or.inr
      exact List.mem_toFinset.mpr ((EdgeFactorSearchDomain.mem_reachablePairs _ _).mpr
        ⟨equal,nonempty_simplePath_iff_directedWalk.mpr path⟩)

private def same {m : ℕ} (table : Finset (Pair m)) (s t : Fin m) : Bool :=
  reach table s t && reach table t s

private theorem same_refl {m : ℕ} (table : Finset (Pair m)) (s : Fin m) : same table s s = true := by
  simp [same,reach]

private theorem same_symm {m : ℕ} {table : Finset (Pair m)} {s t : Fin m} :
    same table s t = true → same table t s = true := by
  simp only [same,Bool.and_eq_true]
  exact And.symm

private theorem same_trans {n : ℕ} {pairs : Finset (Pair n)} {s t u : State n}
    (first : same (closed pairs) s t = true) (second : same (closed pairs) t u = true) :
    same (closed pairs) s u = true := by
  simp only [same, Bool.and_eq_true, reach_iff] at first second ⊢
  obtain ⟨⟨p⟩,⟨q⟩⟩ := first
  obtain ⟨⟨r⟩,⟨l⟩⟩ := second
  exact ⟨⟨p.append r⟩,⟨l.append q⟩⟩

private def first {m : ℕ} (table : Finset (Pair m)) (s : Fin m) : Option (Fin m) :=
  (List.finRange m).find? (same table s)

private def representative {m : ℕ} (table : Finset (Pair m)) (s : Fin m) : Fin m :=
  (first table s).getD s

private theorem representative_mem {m : ℕ} (table : Finset (Pair m)) (s : Fin m) :
    same table s (representative table s) = true := by
  unfold representative
  cases found : first table s with
  | none => exact same_refl table s
  | some q => exact List.find?_some found

private theorem representative_iff {n : ℕ} (pairs : Finset (Pair n)) (s t : State n) :
    representative (closed pairs) s = representative (closed pairs) t ↔ same (closed pairs) s t = true := by
  constructor
  · intro eq
    have left := representative_mem (closed pairs) s
    rw [eq] at left
    exact same_trans left (same_symm (representative_mem (closed pairs) t))
  · intro connected
    have equal : first (closed pairs) s = first (closed pairs) t := by
      apply List.find?_congr
      intro u _
      apply Bool.eq_iff_iff.mpr
      exact ⟨same_trans (same_symm connected), same_trans connected⟩
    cases found : first (closed pairs) s with
    | none =>
      exfalso
      exact (List.find?_eq_none.mp found) s (List.mem_finRange _) (same_refl (closed pairs) s)
    | some q => simp only [representative, ← equal, found, Option.getD_some]

/-- One Boolean closure on `2*n` states checks all signed pairs. -/
def accepts {n : ℕ} (pairs : Finset (Pair n)) : Bool :=
  let table := closed pairs
  (List.finRange n).all (fun u => !(same table (index u 0) (index u 1)))

private theorem accepts_same {n : ℕ} (pairs : Finset (Pair n)) : accepts pairs = true ↔
    ∀ u : Fin n, same (closed pairs) (index u 0) (index u 1) ≠ true := by
  simp [accepts, List.all_eq_true]

private theorem adjacent_classes {n : ℕ} {pairs : Finset (Pair n)} {u v : Fin n}
    (member : (u,v) ∈ pairs) (a b : Fin 2) (different : a ≠ b) :
    same (closed pairs) (index u a) (index v b) = true := by
  simp only [same,Bool.and_eq_true,reach_iff]
  have first := (parityAdjacency_iff pairs (index u a) (index v b)).mpr (by simp [different,member])
  have second := (parityAdjacency_iff pairs (index v b) (index u a)).mpr (by simp [different.symm,member])
  exact ⟨⟨.cons first (.refl _)⟩, ⟨.cons second (.refl _)⟩⟩

private def canonicalColors {n : ℕ} (table : Finset (Pair (n * 2))) (u : Fin n) : Fin 2 :=
  if representative table (index u 0) < representative table (index u 1) then 0 else 1

private theorem canonicalColors_sound {n : ℕ} (pairs : Finset (Pair n)) (accepted : accepts pairs = true) :
    ∀ p ∈ pairs, canonicalColors (closed pairs) p.1 ≠ canonicalColors (closed pairs) p.2 := by
  let rep := representative (closed pairs)
  rintro ⟨u,v⟩ member
  have first : rep (index u 0) = rep (index v 1) :=
    (representative_iff pairs _ _).mpr (adjacent_classes member 0 1 (by decide))
  have second : rep (index u 1) = rep (index v 0) :=
    (representative_iff pairs _ _).mpr (adjacent_classes member 1 0 (by decide))
  have distinct : rep (index u 0) ≠ rep (index u 1) := fun eq =>
    (accepts_same pairs).mp accepted u ((representative_iff pairs _ _).mp eq)
  change canonicalColors (closed pairs) u ≠ canonicalColors (closed pairs) v
  rcases lt_or_gt_of_ne distinct with forward | backward
  · have notBack : ¬ rep (index v 0) < rep (index v 1) := by rw [← second,← first]; exact not_lt_of_ge forward.le
    simp [canonicalColors, ← show rep = representative (closed pairs) from rfl, forward, notBack]
  · have notBack : ¬ rep (index u 0) < rep (index u 1) := not_lt_of_ge backward.le
    have forward : rep (index v 0) < rep (index v 1) := by rw [← second,← first]; exact backward
    simp [canonicalColors, ← show rep = representative (closed pairs) from rfl, forward, notBack]

private theorem color_invariant {n : ℕ} {pairs : Finset (Pair n)} {colors : Fin n → Fin 2}
    (proper : ∀ p ∈ pairs, colors p.1 ≠ colors p.2) {s t : State n}
    (path : DirectedWalk (graph (parityAdjacency pairs)) s t) :
    colors (decode s).1 = (decode s).2 ↔ colors (decode t).1 = (decode t).2 := by
  induction path with
  | refl => rfl
  | @cons start middle finish adjacent _ ih =>
    obtain ⟨differentBits, conflict⟩ := (parityAdjacency_iff pairs start middle).mp adjacent
    have differentColors : colors (decode start).1 ≠ colors (decode middle).1 :=
      conflict.elim (proper _) (fun reverse => (proper _ reverse).symm)
    refine Iff.trans ?_ ih
    simp only [Fin.ext_iff] at differentBits differentColors ⊢
    omega

/-- The executable closure test accepts exactly the instances with a
proper two-coloring, including isolated constraint vertices. -/
theorem accepts_iff {n : ℕ} (pairs : Finset (Pair n)) : accepts pairs = true ↔
    ∃ colors : Fin n → Fin 2, ∀ p ∈ pairs, colors p.1 ≠ colors p.2 := by
  refine ⟨fun accepted => ⟨canonicalColors (closed pairs), canonicalColors_sound pairs accepted⟩,?_⟩
  rintro ⟨colors,proper⟩
  apply (accepts_same pairs).mpr
  intro u contrary
  simp only [same, Bool.and_eq_true] at contrary
  obtain ⟨path⟩ := (reach_iff pairs _ _).mp contrary.1
  have sameColor := color_invariant proper path
  simp only [decode_index] at sameColor
  simp only [Fin.ext_iff] at sameColor
  omega

/-- Construct a canonical coloring from the same doubled closure used
for the decision, when there is no odd conflict obstruction. -/
def coloring {n : ℕ} (pairs : Finset (Pair n)) : Option (Fin n → Fin 2) :=
  let table := closed pairs
  if (List.finRange n).all (fun u => !(same table (index u 0) (index u 1))) then
    some (canonicalColors table)
  else none

theorem coloring_spec {n : ℕ} {pairs : Finset (Pair n)} {color : Fin n → Fin 2}
    (found : coloring pairs = some color) : ∀ p ∈ pairs, color p.1 ≠ color p.2 := by
  unfold coloring at found
  dsimp only at found
  split at found
  · rename_i yes
    cases found
    exact canonicalColors_sound pairs yes
  · cases found

theorem coloring_none_iff {n : ℕ} (pairs : Finset (Pair n)) :
    coloring pairs = none ↔ accepts pairs ≠ true := by
  unfold coloring accepts
  dsimp only
  split <;> simp_all

private def fullInput {n : ℕ} (pairs : Finset (Pair n)) :
    EncodedShortcutReachability.Input (n * 2) :=
  ⟨parityAdjacency pairs, Vector.replicate (n * 2) true⟩

private theorem run_cell_iff {n : ℕ} (pairs : Finset (Pair n)) (s t : State n) :
    (ClosedShortcutMatrix.run (fullInput pairs)).1[s.val][t.val] = true ↔ (s,t) ∈ closed pairs := by
  let D := fullInput pairs
  have all : D.removedSet = Finset.univ := by
    ext v
    simp only [D, EncodedShortcutReachability.Input.mem_removedSet, fullInput,
      Vector.getElem_replicate, Finset.mem_univ]
  have full : ShortcutReachability.restricted D.graph D.removedSet s t = D.graph := by
    ext u v
    simp [ShortcutReachability.restricted, all]
  rw [ClosedShortcutMatrix.run_cell, EncodedShortcutReachability.Input.materialize_cell,
    EncodedShortcutReachability.Input.shortcut_true]
  change (s ≠ t ∧ Nonempty (SimplePath (ShortcutReachability.restricted D.graph D.removedSet s t) s t)) ↔ _
  rw [full, closed, List.mem_toFinset, EdgeFactorSearchDomain.mem_reachablePairs]
  rfl

private theorem index_neq {n : ℕ} (u : Fin n) : index u 0 ≠ index u 1 := by
  intro equal
  have bits := congrArg (fun s => (decode s).2) equal
  simp only [decode_index] at bits
  exact (by decide : (0 : Fin 2) ≠ 1) bits

open EncodedSequenceAccess (Value)
open RetainedGridState (PairFlags)

private def scanOpposite {n : ℕ} (stored : Value) : List (Fin n) → Bool × ℕ
  | [] => (true, 4)
  | u :: tail =>
    let forward := ClosedBooleanMatrix.read stored (index u 0) (index u 1)
    if forward.1 then
      let backward := ClosedBooleanMatrix.read stored (index u 1) (index u 0)
      if backward.1 then (false, forward.2 + backward.2 + 8)
      else
        let rest := scanOpposite stored tail
        (rest.1, forward.2 + backward.2 + rest.2 + 8)
    else
      let rest := scanOpposite stored tail
      (rest.1, forward.2 + rest.2 + 8)

private theorem scanOpposite_value {n : ℕ} (matrix : PairFlags (n * 2)) (vertices : List (Fin n)) :
    (scanOpposite (ClosedBooleanMatrix.encode matrix).1 vertices).1 = vertices.all (fun u =>
      !(matrix[(index u 0).val][(index u 1).val] && matrix[(index u 1).val][(index u 0).val])) := by
  induction vertices with
  | nil => rfl
  | cons u tail ih =>
    simp only [scanOpposite, ClosedBooleanMatrix.read_value, List.all_cons]
    cases matrix[(index u 0).val][(index u 1).val] <;>
      cases matrix[(index u 1).val][(index u 0).val] <;> simp [ih]

private theorem scanOpposite_paid {n : ℕ} (matrix : PairFlags (n * 2)) (vertices : List (Fin n)) :
    (scanOpposite (ClosedBooleanMatrix.encode matrix).1 vertices).2 ≤
      vertices.length * (2 * ClosedBooleanMatrix.readBudget (n * 2) + 8) + 4 := by
  induction vertices with
  | nil => simp [scanOpposite]
  | cons u tail ih =>
    have a := ClosedBooleanMatrix.read_paid matrix (index u 0) (index u 1)
    have b := ClosedBooleanMatrix.read_paid matrix (index u 1) (index u 0)
    simp only [scanOpposite, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · split <;> omega
    · omega

/-- Close the parity matrix once, then read the two opposite cells for each
vertex as needed. No intermediate list of reachable pairs is materialized.
The recorded work covers closure, encoding its result, and the cell scan. -/
def acceptsWithClosureWork {n : ℕ} (pairs : Finset (Pair n)) : Bool × ℕ :=
  let closure := ClosedShortcutMatrix.run (fullInput pairs)
  let packed := ClosedBooleanMatrix.encode closure.1
  let answer := scanOpposite packed.1 (List.finRange n)
  (answer.1, closure.2 + packed.2 + answer.2)

theorem acceptsWithClosureWork_value {n : ℕ} (pairs : Finset (Pair n)) :
    (acceptsWithClosureWork pairs).1 = accepts pairs := by
  simp only [acceptsWithClosureWork, scanOpposite_value, accepts]
  apply List.all_congr rfl
  intro u
  have relates (s t : State n) (ne : s ≠ t) :
      (ClosedShortcutMatrix.run (fullInput pairs)).1[s.val][t.val] = reach (closed pairs) s t := by
    apply Bool.eq_iff_iff.mpr
    rw [run_cell_iff]
    simp [reach, ne]
  rw [relates _ _ (index_neq u), relates _ _ (index_neq u).symm]
  rfl

/-- A polynomial envelope for the recorded work after constructing the
parity adjacency, in the existing closed matrix storage cost model. -/
def closureWorkBudget {R : Type*} [Semiring R] (n : R) : R :=
  ClosedShortcutMatrix.budget (n * 2) + ClosedBooleanMatrix.encodeBudget (n * 2) +
    (n * (2 * ClosedBooleanMatrix.readBudget (n * 2) + 8) + 4)

theorem acceptsWithClosureWork_paid {n : ℕ} (pairs : Finset (Pair n)) :
    (acceptsWithClosureWork pairs).2 ≤ closureWorkBudget n := by
  let closure := ClosedShortcutMatrix.run (fullInput pairs)
  have close := ClosedShortcutMatrix.run_paid (fullInput pairs)
  have pack := ClosedBooleanMatrix.encode_paid closure.1
  have scan := scanOpposite_paid closure.1 (List.finRange n)
  simp only [List.length_finRange] at scan
  exact Nat.add_le_add (Nat.add_le_add close pack) scan

theorem closureWorkBudget_eval (n : Polynomial ℕ) (x : ℕ) :
    (closureWorkBudget n).eval x = closureWorkBudget (n.eval x) := by
  simp only [closureWorkBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, ClosedShortcutMatrix.budget_eval, ClosedBooleanMatrix.encodeBudget_eval,
    ClosedBooleanMatrix.readBudget_eval]

end DirectedFlowCutGap.ConflictParity
