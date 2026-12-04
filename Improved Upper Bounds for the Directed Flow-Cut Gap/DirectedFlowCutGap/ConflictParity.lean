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

private theorem sound {n : ℕ} (pairs : Finset (Pair n)) (accepted : accepts pairs = true) :
    ∃ colors : Fin n → Fin 2, ∀ p ∈ pairs, colors p.1 ≠ colors p.2 := by
  let rep := representative (closed pairs)
  let colors : Fin n → Fin 2 := fun u => if rep (index u 0) < rep (index u 1) then 0 else 1
  refine ⟨colors,?_⟩
  rintro ⟨u,v⟩ member
  have first : rep (index u 0) = rep (index v 1) :=
    (representative_iff pairs _ _).mpr (adjacent_classes member 0 1 (by decide))
  have second : rep (index u 1) = rep (index v 0) :=
    (representative_iff pairs _ _).mpr (adjacent_classes member 1 0 (by decide))
  have distinct : rep (index u 0) ≠ rep (index u 1) := fun eq =>
    (accepts_same pairs).mp accepted u ((representative_iff pairs _ _).mp eq)
  change colors u ≠ colors v
  rcases lt_or_gt_of_ne distinct with forward | backward
  · have notBack : ¬ rep (index v 0) < rep (index v 1) := by rw [← second,← first]; exact not_lt_of_ge forward.le
    simp [colors, forward, notBack]
  · have notBack : ¬ rep (index u 0) < rep (index u 1) := not_lt_of_ge backward.le
    have forward : rep (index v 0) < rep (index v 1) := by rw [← second,← first]; exact backward
    simp [colors, forward, notBack]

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
  refine ⟨sound pairs,?_⟩
  rintro ⟨colors,proper⟩
  apply (accepts_same pairs).mpr
  intro u contrary
  simp only [same, Bool.and_eq_true] at contrary
  obtain ⟨path⟩ := (reach_iff pairs _ _).mp contrary.1
  have sameColor := color_invariant proper path
  simp only [decode_index] at sameColor
  simp only [Fin.ext_iff] at sameColor
  omega

end DirectedFlowCutGap.ConflictParity
