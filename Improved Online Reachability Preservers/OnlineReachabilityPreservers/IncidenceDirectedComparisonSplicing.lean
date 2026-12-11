import OnlineReachabilityPreservers.IncidenceInsertionObstructions
import Mathlib.Data.Fintype.Pi

/-! Directed comparison obstructions and splicing overlapping detours. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- A simple directed chain outside the proposed river, using each of
its supporting rows at most once. -/
structure ComparisonDetour {I V : Type*} [DecidableEq V] (rows : I → List V)
    (river : I) (start finish : V) (d : ℕ) where
  vertex : Fin (d + 2) → V
  arc : Fin (d + 1) → I
  atStart : vertex 0 = start
  atFinish : vertex (Fin.last (d + 1)) = finish
  distinctVertices : Function.Injective vertex
  distinctArcs : Function.Injective arc
  offRiver : ∀ a, river ≠ arc a
  step : ∀ a, Before rows (arc a) (vertex a.castSucc) (vertex a.succ)

/-- The proposed comparison is blocked by a bridge in which it supplies
the river and all the arcs already belong to other rows. -/
def forbiddenRiverComparison {I V : Type*} [LinearOrder I] [DecidableEq V]
    (half : Bool) (k : ℕ) (rows : I → List V) (i : I) (u v : V) : Prop :=
  ∃ d, d+2 ≤ k ∧ ∃ detour : ComparisonDetour rows i u v d,
    half = false ∨ detour.arc (Fin.last d) < i

/-- The proposed comparison is blocked by a bridge in which it supplies
one arc, and all remaining comparisons are original. -/
def forbiddenArcComparison {I V : Type*} [LinearOrder I] [DecidableEq V]
    (half : Bool) (k : ℕ) (rows : I → List V) (i : I) (u v : V) : Prop :=
  ∃ d, d+2 ≤ k ∧ ∃ slot : Fin (d+1), ∃
    bridge : Bridge (fun j x y => Before rows j x y ∨ (j=i ∧ x=u ∧ y=v)) d,
    bridge.arc slot = i ∧ bridge.vertex slot.castSucc = u ∧ bridge.vertex slot.succ = v ∧
    (half = false ∨ bridge.arc (Fin.last d) < bridge.river)

/-- On an admissible family every blocked comparison has a certificate
identifying its unique role in that witness. -/
theorem forbiddenAddedComparison_iff_river_or_arc {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {u v : V}
    (free : localOrderAdmissible half k rows) :
    forbiddenAddedComparison half k rows i u v ↔
      forbiddenRiverComparison half k rows i u v ∨ forbiddenArcComparison half k rows i u v := by
  have noOld {d : ℕ} (short : d+2 ≤ k) (b : Bridge (Before rows) d)
      (mode : half = false ∨ b.arc (Fin.last d) < b.river) : False := by
    cases half
    · exact (free short).false b
    · exact free short b (mode.resolve_left (by decide))
  constructor
  · rintro ⟨d,short,b,mode⟩
    have originalOff {j x y} (off : j ≠ i) (step : Before rows j x y ∨ (j=i ∧ x=u ∧ y=v)) :
        Before rows j x y := step.resolve_right (fun step => off step.1)
    by_cases river : b.river = i
    · have originalArcs a := originalOff (fun eq => b.river_ne_arc a (river.trans eq.symm)) (b.arcStep a)
      rcases b.riverStep with originalRiver | ⟨_,atStart,atFinish⟩
      · exact (noOld short {b with riverStep := originalRiver, arcStep := originalArcs} mode).elim
      · exact Or.inl ⟨d,short,⟨b.vertex,b.arc,atStart,atFinish,b.distinctVertices,b.distinctArcs,
          fun a eq => b.river_ne_arc a (river.trans eq), originalArcs⟩,by simpa only [river] using mode⟩
    have riverStep := originalOff river b.riverStep
    by_cases arc : ∃ a, b.arc a = i
    · obtain ⟨a,atRow⟩ := arc
      rcases b.arcStep a with originalArc | ⟨_,atStart,atFinish⟩
      · have arcSteps (t) : Before rows (b.arc t) (b.vertex t.castSucc) (b.vertex t.succ) := by
          by_cases same : t = a
          · subst t
            exact originalArc
          · exact originalOff (fun eq => same (b.distinctArcs (eq.trans atRow.symm))) (b.arcStep t)
        exact (noOld short {b with riverStep := riverStep, arcStep := arcSteps} mode).elim
      · exact Or.inr ⟨d,short,a,b,atRow,atStart,atFinish,mode⟩
    let old : Bridge (Before rows) d :=
      { b with
        riverStep := riverStep
        arcStep := fun a => originalOff (fun eq => arc ⟨a,eq⟩) (b.arcStep a) }
    exact (noOld short old mode).elim
  · rintro (⟨d,short,detour,mode⟩ | ⟨d,short,slot,b,_,_,_,mode⟩)
    · let b : Bridge (fun j x y => Before rows j x y ∨ (j=i ∧ x=u ∧ y=v)) d :=
        ⟨detour.vertex,detour.arc,i,detour.distinctVertices,detour.distinctArcs,detour.offRiver,
          Or.inr ⟨rfl,detour.atStart,detour.atFinish⟩,fun a => Or.inl (detour.step a)⟩
      exact ⟨d,short,b,mode⟩
    · exact ⟨d,short,b,mode⟩

private theorem injective_add_cases {W : Type*} {s t : ℕ} {f : Fin s → W} {g : Fin t → W}
    (injectiveF : Function.Injective f) (injectiveG : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) : Function.Injective (Fin.addCases f g) := by
  intro i j equal
  induction i using (Fin.addCases (m := s) (n := t)) with
  | left i =>
    induction j using (Fin.addCases (m := s) (n := t)) with
    | left j =>
      simp only [Fin.addCases_left] at equal
      exact congrArg (Fin.castAdd t) (injectiveF equal)
    | right j =>
      exact (disjoint i j (by simpa only [Fin.addCases_left,Fin.addCases_right] using equal)).elim
  | right i =>
    induction j using (Fin.addCases (m := s) (n := t)) with
    | left j =>
      exact (disjoint j i (by simpa only [Fin.addCases_left,Fin.addCases_right] using equal.symm)).elim
    | right j =>
      simp only [Fin.addCases_right] at equal
      exact congrArg (Fin.natAdd s) (injectiveG equal)

/-- Join the two chains at their common endpoint. The junction belongs to
the right-side indexing, so the disjointness test omits it on the left. -/
def ComparisonDetour.splice {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    {v x u : V} {a b : ℕ} (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (verticesDisjoint : ∀ j : Fin (a+1), ∀ t, left.vertex j.castSucc ≠ right.vertex t)
    (arcsDisjoint : ∀ j t, left.arc j ≠ right.arc t) :
    ComparisonDetour rows i v u (a+1+b) := by
  let vertex : Fin ((a+1)+(b+2)) → V := Fin.addCases (fun j => left.vertex j.castSucc) right.vertex
  let arc : Fin ((a+1)+(b+1)) → I := Fin.addCases left.arc right.arc
  refine ⟨vertex,arc,?_,?_,?_,?_,?_,?_⟩
  · change vertex (Fin.castAdd (b+2) (0 : Fin (a+1))) = v
    simpa only [vertex,Fin.addCases_left,Fin.castSucc_zero] using left.atStart
  · have last : Fin.last (a+1+b+1) = Fin.natAdd (a+1) (Fin.last (b+1)) := Fin.ext rfl
    rw [last]
    simpa only [vertex,Fin.addCases_right] using right.atFinish
  · exact injective_add_cases (left.distinctVertices.comp (Fin.castSucc_injective (a+1))) right.distinctVertices verticesDisjoint
  · exact injective_add_cases left.distinctArcs right.distinctArcs arcsDisjoint
  · intro j
    induction j using (Fin.addCases (m := a+1) (n := b+1)) with
    | left j => simpa only [arc,Fin.addCases_left] using left.offRiver j
    | right j => simpa only [arc,Fin.addCases_right] using right.offRiver j
  · intro j
    induction j using (Fin.addCases (m := a+1) (n := b+1)) with
    | left j =>
      have first : (Fin.castAdd (b+1) j).castSucc = Fin.castAdd (b+2) j := Fin.ext rfl
      rw [first]
      simp only [arc,vertex,Fin.addCases_left]
      by_cases interior : j.val+1 < a+1
      · let next : Fin (a+1) := ⟨j.val+1,interior⟩
        have second : (Fin.castAdd (b+1) j).succ = Fin.castAdd (b+2) next := Fin.ext rfl
        rw [second,Fin.addCases_left]
        exact left.step j
      · have atEnd : j.val+1 = a+1 := by have h := j.isLt; omega
        have second : (Fin.castAdd (b+1) j).succ = Fin.natAdd (a+1) (0 : Fin (b+2)) := Fin.ext (by
          simpa only [Fin.val_succ,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero] using atEnd)
        have originalEnd : j.succ = Fin.last (a+1) := Fin.ext atEnd
        rw [second,Fin.addCases_right,right.atStart]
        have finish : left.vertex j.succ = x := originalEnd ▸ left.atFinish
        simpa only [finish] using left.step j
    | right j =>
      simpa only [arc,vertex,← Fin.natAdd_castSucc,Fin.succ_natAdd,Fin.addCases_right] using right.step j

theorem ComparisonDetour.splice_final_arc {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    {v x u : V} {a b : ℕ} (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (verticesDisjoint : ∀ j : Fin (a+1), ∀ t, left.vertex j.castSucc ≠ right.vertex t)
    (arcsDisjoint : ∀ j t, left.arc j ≠ right.arc t) :
    (left.splice right verticesDisjoint arcsDisjoint).arc (Fin.last (a+1+b)) = right.arc (Fin.last b) := by
  have last : Fin.last (a+1+b) = Fin.natAdd (a+1) (Fin.last b) := Fin.ext rfl
  rw [last]
  simp only [ComparisonDetour.splice,Fin.addCases_right]

private def ComparisonDetour.segment {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    {v u : V} {d : ℕ} (detour : ComparisonDetour rows i v u d)
    (offset q : ℕ) (fit : offset+q ≤ d) :
    ComparisonDetour rows i (detour.vertex ⟨offset,by omega⟩)
      (detour.vertex ⟨offset+(q+1),by omega⟩) q := by
  let vertexIndex (j : Fin (q+2)) : Fin (d+2) := ⟨offset+j.val,by have h := j.isLt; omega⟩
  let arcIndex (j : Fin (q+1)) : Fin (d+1) := ⟨offset+j.val,by have h := j.isLt; omega⟩
  refine ⟨detour.vertex ∘ vertexIndex,detour.arc ∘ arcIndex,rfl,rfl,?_,?_,fun j => detour.offRiver _,?_⟩
  · apply detour.distinctVertices.comp
    intro j t eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · apply detour.distinctArcs.comp
    intro j t eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · intro j
    exact detour.step (arcIndex j)

private def ComparisonDetour.withEndpoints {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    {v u v' u' : V} {d : ℕ} (detour : ComparisonDetour rows i v u d) (first : v = v') (last : u = u') :
    ComparisonDetour rows i v' u' d :=
  { detour with
    atStart := detour.atStart.trans first
    atFinish := detour.atFinish.trans last }

private theorem existing_river_excludes_detour {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v u : V} {d : ℕ}
    (free : localOrderAdmissible half k rows) (original : Before rows i v u)
    (detour : ComparisonDetour rows i v u d) (short : d+2 ≤ k)
    (mode : half = false ∨ detour.arc (Fin.last d) < i) : False := by
  let bridge : Bridge (Before rows) d :=
    ⟨detour.vertex,detour.arc,i,detour.distinctVertices,detour.distinctArcs,detour.offRiver,
      by simpa only [detour.atStart,detour.atFinish] using original,detour.step⟩
  cases half
  · exact (free short).false bridge
  · exact free short bridge (mode.resolve_left (by decide))

/-- If the original row orders the two endpoints of two short detours,
the detours must share a supporting row. In half mode there is one
further possibility: the first detour already reaches the terminal,
and a comparison landing there arrives no earlier than the river. -/
theorem conflicting_river_detours_share_row_or_late_terminal {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (original : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (mode : half = false ∨ right.arc (Fin.last b) < i) :
    (∃ j t, left.arc j = right.arc t) ∨
      ∃ t : Fin (a+1), left.vertex t.succ = u ∧ half = true ∧ i < left.arc t ∧
        0 < t.val ∧ t.val < a := by
  classical
  by_cases shared : ∃ j t, left.arc j = right.arc t
  · exact Or.inl shared
  have separate (j t) : left.arc j ≠ right.arc t := fun eq => shared ⟨j,t,eq⟩
  by_cases endsOnLeft : ∃ j, left.vertex j = u
  · obtain ⟨j,arrives⟩ := endsOnLeft
    have positive : 0 < j.val := by
      by_contra! h
      have zero : j = 0 := Fin.ext (by change j.val = 0; omega)
      exact listBefore_ne original (left.atStart.symm.trans (zero ▸ arrives))
    let t : Fin (a+1) := ⟨j.val-1,by have h := j.isLt; omega⟩
    have next : t.succ = j := Fin.ext (by simp only [t,Fin.val_succ]; omega)
    let prefixDetour : ComparisonDetour rows i v u t.val :=
      (left.segment 0 t.val (by have h := t.isLt; omega)).withEndpoints left.atStart (by
        have index : (⟨0+(t.val+1),by have h := t.isLt; omega⟩ : Fin (a+2)) = j :=
          (Fin.ext (Nat.zero_add _)).trans next
        rwa [index])
    have finalArc : prefixDetour.arc (Fin.last t.val) = left.arc t :=
      congrArg left.arc (Fin.ext (Nat.zero_add _))
    by_cases early : half = false ∨ left.arc t < i
    · exact (existing_river_excludes_detour free original prefixDetour
        (by have h := t.isLt; omega) (by simpa only [finalArc] using early)).elim
    · have trueHalf : half = true := Bool.eq_true_of_not_eq_false (fun h => early (Or.inl h))
      have into : left.vertex t.succ = u := next ▸ arrives
      have late : i < left.arc t :=
        lt_of_le_of_ne (le_of_not_gt (fun h => early (Or.inr h))) (left.offRiver t)
      have notFirst : 0 < t.val := by
        by_contra! h
        have first : t.castSucc = 0 := Fin.ext (by change t.val = 0; omega)
        have comparison : Before rows (left.arc t) v u := by
          simpa only [first,left.atStart,into] using left.step t
        have halfFree : HalfBridgeFree (Before rows) k := by
          simpa only [localOrderAdmissible,trueHalf,ite_true] using free
        exact no_parallel_list_steps halfFree (by omega) (ne_of_gt late) comparison original
      have notFinal : t.val < a := by
        by_contra! h
        have finish : t.succ = Fin.last (a+1) := Fin.ext (by
          change t.val+1 = a+1
          have fits := t.isLt
          omega)
        have eq : x = u := left.atFinish.symm.trans (finish ▸ into)
        have impossible := congrArg Fin.val (right.distinctVertices
          (right.atStart.trans (eq.trans right.atFinish.symm)))
        change 0 = b+1 at impossible
        omega
      exact Or.inr ⟨t,into,trueHalf,late,notFirst,notFinal⟩
  have terminalOutside (j : Fin (a+2)) : left.vertex j ≠ u := fun eq => endsOnLeft ⟨j,eq⟩
  let touches (m : ℕ) := ∃ fits : m < a+2, ∃ j, left.vertex ⟨m,fits⟩=right.vertex j
  have someTouch : ∃ m, touches m :=
    ⟨a+1,by omega,0,left.atFinish.trans right.atStart.symm⟩
  let m := Nat.find someTouch
  obtain ⟨mFit,j,touch⟩ := Nat.find_spec someTouch
  have beforeFinal : j.val ≤ b := by
    by_contra! h
    have terminal : j = Fin.last (b+1) := Fin.ext (by have fit := j.isLt; simpa using (show j.val=b+1 by omega))
    exact terminalOutside ⟨m,mFit⟩ (touch.trans (terminal ▸ right.atFinish))
  let tailSize := b-j.val
  have tailFits : j.val+tailSize = b := by dsimp [tailSize]; omega
  let tail : ComparisonDetour rows i (left.vertex ⟨m,mFit⟩) u tailSize :=
    (right.segment j.val tailSize tailFits.le).withEndpoints
    (show right.vertex ⟨j.val, by have h := j.isLt; omega⟩ = left.vertex ⟨m,mFit⟩ from touch.symm)
    (by
      have index : (⟨j.val+(tailSize+1),by omega⟩ : Fin (b+2)) = Fin.last (b+1) :=
        Fin.ext (by change j.val+(tailSize+1) = b+1; omega)
      simpa only [index] using right.atFinish)
  have tailFinal : tail.arc (Fin.last tailSize) = right.arc (Fin.last b) :=
    congrArg right.arc (Fin.ext tailFits)
  have tailMode : half = false ∨ tail.arc (Fin.last tailSize) < i := by
    simpa only [tailFinal] using mode
  by_cases atStart : m = 0
  · let route := tail.withEndpoints (by
      have index : (⟨m,mFit⟩ : Fin (a+2)) = 0 := Fin.ext atStart
      simpa only [index] using left.atStart) rfl
    exact (existing_river_excludes_detour free original route (by dsimp [tailSize]; omega) tailMode).elim
  let headSize := m-1
  have headFits : headSize+1=m := by dsimp [headSize]; omega
  let head : ComparisonDetour rows i v (left.vertex ⟨m,mFit⟩) headSize :=
    (left.segment 0 headSize (by dsimp [headSize]; omega)).withEndpoints
      left.atStart (congrArg left.vertex (Fin.ext ((Nat.zero_add _).trans headFits)))
  have noCross (s : Fin (headSize+1)) (t : Fin (tailSize+2)) :
      head.vertex s.castSucc ≠ tail.vertex t := by
    intro eq
    have small : s.val < m := by have fit := s.isLt; omega
    apply Nat.find_min someTouch small
    refine ⟨by omega,⟨j.val+t.val,by have h := t.isLt; omega⟩,?_⟩
    have leftIndex : (⟨0+s.val,by omega⟩ : Fin (a+2)) = ⟨s.val,by omega⟩ := Fin.ext (Nat.zero_add _)
    change left.vertex ⟨0+s.val,by omega⟩ = _ at eq
    rwa [leftIndex] at eq
  have offArcs (s : Fin (headSize+1)) (t : Fin (tailSize+1)) :
      head.arc s ≠ tail.arc t :=
    separate ⟨0+s.val,by have h := s.isLt; omega⟩ ⟨j.val+t.val,by have h := t.isLt; omega⟩
  let joined := head.splice tail noCross offArcs
  have last : joined.arc (Fin.last (headSize+1+tailSize)) = tail.arc (Fin.last tailSize) :=
    head.splice_final_arc tail noCross offArcs
  exact (existing_river_excludes_detour free original joined
    (by dsimp [headSize,tailSize]; omega) (by simpa only [last] using tailMode)).elim

/-- When every insertion position is blocked, there are conflicting
bounds witnessed by an arc, by a shared endpoint, or by two river
detours. In the last case a short joined chain requires a shared
supporting row or the half-mode late-terminal exception. -/
theorem blocked_insertion_arc_or_river_obstructions {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {x : V}
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (missing : x ∉ rows i)
    (noPosition : ¬ ∃ t ≤ (rows i).length, localOrderAdmissible half k (insertIncidenceAt rows i x t)) :
    ∃ u ∈ rows i, ∃ v ∈ rows i, (rows i).idxOf v ≤ (rows i).idxOf u ∧
      forbiddenAddedComparison half k rows i x u ∧ forbiddenAddedComparison half k rows i v x ∧
      (forbiddenArcComparison half k rows i x u ∨ forbiddenArcComparison half k rows i v x ∨ u = v ∨
        ∃ a b, a+2 ≤ k ∧ b+2 ≤ k ∧
          ∃ left : ComparisonDetour rows i v x a, ∃ right : ComparisonDetour rows i x u b,
            (half = false ∨ left.arc (Fin.last a) < i) ∧
            (half = false ∨ right.arc (Fin.last b) < i) ∧
            (k < a+b+3 ∨ (∃ j t, left.arc j = right.arc t) ∨
              ∃ t : Fin (a+1), left.vertex t.succ = u ∧ half = true ∧ i < left.arc t ∧
                0 < t.val ∧ t.val < a)) := by
  rw [exists_admissible_insertion_iff simple free missing] at noPosition
  push Not at noPosition
  obtain ⟨u,hu,v,hv,blockedOut,blockedIn,notBefore⟩ := noPosition
  have order : (rows i).idxOf v ≤ (rows i).idxOf u :=
    le_of_not_gt (fun early => notBefore ⟨hu,hv,early⟩)
  refine ⟨u,hu,v,hv,order,blockedOut,blockedIn,?_⟩
  rcases (forbiddenAddedComparison_iff_river_or_arc free).mp blockedOut with ⟨b,shortB,right,rightMode⟩ | arc
  · rcases (forbiddenAddedComparison_iff_river_or_arc free).mp blockedIn with ⟨a,shortA,left,leftMode⟩ | arc
    · by_cases same : u = v
      · exact Or.inr (Or.inr (Or.inl same))
      refine Or.inr (Or.inr (Or.inr ⟨a,b,shortA,shortB,left,right,leftMode,rightMode,?_⟩))
      by_cases long : k < a+b+3
      · exact Or.inl long
      have ordered : Before rows i v u := by
        rcases listBefore_total hv hu (Ne.symm same) with native | opposite
        · exact native
        · exact (notBefore opposite).elim
      exact Or.inr (conflicting_river_detours_share_row_or_late_terminal free ordered left right
        (Nat.le_of_not_gt long) rightMode)
    · exact Or.inr (Or.inl arc)
  · exact Or.inl arc

namespace SourceAudit

/-- The old river is row 3. The first detour reaches its terminal on
row 4, then continues on row 1 to the missing label. -/
def lateTerminalInsertionRows : Fin 5 → List (Fin 4) :=
  ![[0,1],[2,3],[3,2],[0,2],[1,2]]

private def lateTerminalHasHalfBridge (d : ℕ) : Prop :=
  ∃ (arc : Fin (d+1) → Fin 5) (river : Fin 5),
    arc (Fin.last d) < river ∧ (∀ j, river ≠ arc j) ∧ (∀ j t, arc j=arc t → j=t) ∧
    ∃ vertex : Fin (d+2) → Fin 4, (∀ j t, vertex j=vertex t → j=t) ∧
      Before lateTerminalInsertionRows river (vertex 0) (vertex (Fin.last (d+1))) ∧
      ∀ t, Before lateTerminalInsertionRows (arc t) (vertex t.castSucc) (vertex t.succ)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 4000 in
private theorem lateTerminal_no_small_bridge : ¬ lateTerminalHasHalfBridge 0 ∧
    ¬ lateTerminalHasHalfBridge 1 ∧ ¬ lateTerminalHasHalfBridge 2 := by
  unfold lateTerminalHasHalfBridge SourceAudit.BeforeIn
  decide

/-- The order in the late-terminal example excludes half bridges of
every size. Four labels bound the only possible sizes by four. -/
theorem lateTerminalInsertionRows_half_free (k : ℕ) : HalfBridgeFree (Before lateTerminalInsertionRows) k := by
  intro d _ b mode
  have size := Fintype.card_le_of_injective b.vertex b.distinctVertices
  simp only [Fintype.card_fin] at size
  have bad : lateTerminalHasHalfBridge d :=
    ⟨b.arc,b.river,mode,b.river_ne_arc,fun _ _ eq => b.distinctArcs eq,b.vertex,
      fun _ _ eq => b.distinctVertices eq,b.riverStep,b.arcStep⟩
  have casesD : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases casesD with eq | eq | eq
  · exact lateTerminal_no_small_bridge.1 (eq ▸ bad)
  · exact lateTerminal_no_small_bridge.2.1 (eq ▸ bad)
  · exact lateTerminal_no_small_bridge.2.2 (eq ▸ bad)

private def lateTerminalIncoming : ComparisonDetour lateTerminalInsertionRows (3 : Fin 5)
    (0 : Fin 4) 3 2 where
  vertex := ![0,1,2,3]
  arc := ![0,4,1]
  atStart := rfl
  atFinish := rfl
  distinctVertices := by decide
  distinctArcs := by decide
  offRiver := by decide
  step := by unfold BeforeIn; decide

private def lateTerminalOutgoing : ComparisonDetour lateTerminalInsertionRows (3 : Fin 5)
    (3 : Fin 4) 2 0 where
  vertex := ![3,2]
  arc := ![2]
  atStart := rfl
  atFinish := rfl
  distinctVertices := by decide
  distinctArcs := by decide
  offRiver := by decide
  step := by unfold BeforeIn; decide

/-- At cutoff five the two proposed river detours have disjoint row
sets, although inserting label 3 on row 3 is impossible. -/
theorem lateTerminalInsertionRows_blocked_disjoint_rivers :
    (∃ incoming : ComparisonDetour lateTerminalInsertionRows (3 : Fin 5) (0 : Fin 4) 3 2,
      ∃ outgoing : ComparisonDetour lateTerminalInsertionRows (3 : Fin 5) (3 : Fin 4) 2 0,
        incoming.arc (Fin.last 2) < 3 ∧ outgoing.arc (Fin.last 0) < 3 ∧
        (∀ j t, incoming.arc j ≠ outgoing.arc t) ∧ incoming.vertex (2 : Fin 4) = 2 ∧
        (3 : Fin 5) < incoming.arc (1 : Fin 3)) ∧
    ¬ (∃ t ≤ (lateTerminalInsertionRows 3).length,
        localOrderAdmissible true 5 (insertIncidenceAt lateTerminalInsertionRows 3 3 t)) := by
  have free : localOrderAdmissible true 5 lateTerminalInsertionRows := lateTerminalInsertionRows_half_free 5
  have simple : ∀ i, (lateTerminalInsertionRows i).Nodup := by decide
  have missing : (3 : Fin 4) ∉ lateTerminalInsertionRows 3 := by decide
  have out : forbiddenAddedComparison true 5 lateTerminalInsertionRows 3 3 2 :=
    (forbiddenAddedComparison_iff_river_or_arc free).mpr
      (Or.inl ⟨0,by decide,lateTerminalOutgoing,Or.inr (by decide)⟩)
  have into : forbiddenAddedComparison true 5 lateTerminalInsertionRows 3 0 3 :=
    (forbiddenAddedComparison_iff_river_or_arc free).mpr
      (Or.inl ⟨2,by decide,lateTerminalIncoming,Or.inr (by decide)⟩)
  refine ⟨⟨lateTerminalIncoming,lateTerminalOutgoing,by decide⟩,?_⟩
  rw [exists_admissible_insertion_iff simple free missing]
  intro admissible
  have reversed := admissible 2 (by decide) 0 (by decide) out into
  exact (by unfold BeforeIn; decide : ¬ Before lateTerminalInsertionRows 3 2 0) reversed

end SourceAudit

end OnlineReachabilityPreservers
