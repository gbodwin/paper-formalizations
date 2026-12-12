import OnlineReachabilityPreservers.DetourReverse

/-! A shortest competing walk would give a short cycle on distinct rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}

theorem NoCycle.unique (safe : NoCycle rows h) (pos : 0 < h)
    (free : BridgeFree (Before rows) (h+5)) :
    ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y := by
  intro i j x y diff xi xj yi yj
  have impossible {u v} (uv : Before rows i u v) (uj : u ∈ rows j) (vj : v ∈ rows j) : False := by
    have off : i ∉ [j] := by simpa using diff
    rcases listBefore_total (paths := rows) uj vj (listBefore_ne uv) with f|b
    · exact (Route.single f).forbidden (by simp) off uv (by simp) free
    exact safe uv (.single b) (by simp) off pos
  by_contra ne
  rcases listBefore_total (paths := rows) xi yi ne with f|b
  · exact impossible f xj yj
  exact impossible b yj xj

private theorem gap_bound (safe : NoCycle rows h)
    {P x y l} (w : OtherRowWalk rows P x y l)
    (short : ∀ {q}, OtherRowWalk rows P x y q → l ≤ q)
    {a b : ℕ} (lt : a < b) (last : b < l) (same : w.row a = w.row b) :
    h < b-(a+1) := by
  classical
  let occurs (d : ℕ) := ∃ i j, i < j ∧ j < l ∧ w.row i = w.row j ∧ j-(i+1) = d
  have ex : ∃ d, occurs d := ⟨_,a,b,lt,last,same,rfl⟩
  obtain ⟨i,j,ij,inside,eq,len⟩ := Nat.find_spec ex
  let d := j-(i+1)
  have minimal (s t : ℕ) (st : s < t) (ht : t < l) (e : w.row s = w.row t) : d ≤ t-(s+1) :=
    len.trans_le (Nat.find_min' ex (show occurs (t-(s+1)) from ⟨s,t,st,ht,e,rfl⟩))
  have goal := minimal a b lt last same
  by_contra! small
  have back := (shortest_otherRowWalk w (fun r => short r)).2 i j ij inside eq
  have head := (w.step i (by omega)).2
  rw [eq] at head
  have tail := (w.step j inside).2
  have close : Before rows (w.row j) (w.vertex j) (w.vertex (i+1)) :=
    ⟨tail.1,head.2.1,tail.2.2.trans (back.2.2.trans head.2.2)⟩
  have endEq : i+1+d = j := by unfold d; omega
  have trail := Route.segment (rows := rows) w.vertex w.row (i+1) d
    (fun q _ hq => (w.step q (by omega)).2)
  rw [endEq] at trail
  apply safe close trail
  · apply List.nodup_ofFn.mpr
    have distinct (s t : Fin d) (ord : s.val < t.val)
        (e : w.row (i+1+s.val) = w.row (i+1+t.val)) : False := by
      have := minimal _ _ (by omega : i+1+s.val < i+1+t.val) (by omega) e
      omega
    intro s t e
    rcases lt_trichotomy s.val t.val with st|st|st
    · exact (distinct s t st e).elim
    · exact Fin.ext st
    exact (distinct t s st e.symm).elim
  · intro member
    obtain ⟨q,hq⟩ := List.mem_ofFn.mp member
    change w.row (i+1+q.val) = w.row j at hq
    have := minimal _ _ (by omega : i+1+q.val < j) inside hq
    omega
  · rw [List.length_ofFn]
    omega

theorem NoCycle.noWalk (safe : NoCycle rows h) (pos : 0 < h)
    (free : BridgeFree (Before rows) (h+5)) : NoShortOtherRowWalk rows (h+5) := by
  classical
  intro i x y l small compare
  refine ⟨fun w => ?_⟩
  have existsWalk : ∃ q, Nonempty (OtherRowWalk rows i x y q) := ⟨l,⟨w⟩⟩
  obtain ⟨shortest⟩ := Nat.find_spec existsWalk
  have short {q} (other : OtherRowWalk rows i x y q) : Nat.find existsWalk ≤ q :=
    Nat.find_min' existsWalk ⟨other⟩
  have bound := short w
  obtain ⟨a,b,order,inside,same⟩ :=
    shortest_otherRowWalk_exists_repeat shortest (fun other => short other) free compare (by omega)
  have gap := gap_bound safe shortest (fun other => short other) order inside same
  have extensions := shortest_otherRowWalk_repeat_extensions shortest (fun other => short other)
    (safe.unique pos free) free (by omega) compare order inside same
  omega

theorem rectangles {n p : ℕ} {core : Fin p → List (Fin n)}
    (ss : ∀ i, (core i).Nodup) (safe : NoShortOtherRowWalk core h)
    (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ) :
    BridgeFree (Before (listRegularizedPaths (restrictListPaths core A B) D L)) h := by
  refine listRegularizedPaths_fullFree_of_no_short_otherRowWalk (restrictListPaths core A B)
    (fun i => restrictListPath_nodup (ss i.val) A) ?_ D L
  intro i x y l small xy
  refine ⟨fun w => ?_⟩
  apply (safe small (restrictListPaths_step (paths := core) (A := A) (B := B)
    (i := i) (ss i.val) xy)).false
  exact ⟨Subtype.val ∘ w.vertex,Subtype.val ∘ w.row,congrArg Subtype.val w.first,
    congrArg Subtype.val w.last,fun q hq =>
      ⟨fun e => (w.step q hq).1 (Subtype.ext e),
        restrictListPaths_step (paths := core) (A := A) (B := B) (i := w.row q)
          (ss _) (w.step q hq).2⟩⟩

end OnlineReachabilityPreservers.Detour
