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


private theorem existing_river_excludes_first_detour_contact {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (original : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (mode : half = false ∨ right.arc (Fin.last b) < i)
    (m : ℕ) (mFit : m<a+2) (j : Fin (b+2))
    (touch : left.vertex ⟨m,mFit⟩ = right.vertex j) (beforeFinal : j.val ≤ b)
    (noEarlier : ∀ s, s<m → ∀ fit : s<a+2, ∀ t, left.vertex ⟨s,fit⟩ ≠ right.vertex t)
    (separate : ∀ s : Fin (a+1), s.val < m → ∀ t, left.arc s ≠ right.arc t) : False := by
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
    exact existing_river_excludes_detour free original route (by dsimp [tailSize]; omega) tailMode
  let headSize := m-1
  have headFits : headSize+1=m := by dsimp [headSize]; omega
  let head : ComparisonDetour rows i v (left.vertex ⟨m,mFit⟩) headSize :=
    (left.segment 0 headSize (by dsimp [headSize]; omega)).withEndpoints
      left.atStart (congrArg left.vertex (Fin.ext ((Nat.zero_add _).trans headFits)))
  have noCross (s : Fin (headSize+1)) (t : Fin (tailSize+2)) :
      head.vertex s.castSucc ≠ tail.vertex t := by
    intro eq
    have small : s.val < m := by have fit := s.isLt; omega
    apply noEarlier s.val small (by omega) ⟨j.val+t.val,by have h := t.isLt; omega⟩
    have leftIndex : (⟨0+s.val,by omega⟩ : Fin (a+2)) = ⟨s.val,by omega⟩ := Fin.ext (Nat.zero_add _)
    change left.vertex ⟨0+s.val,by omega⟩ = _ at eq
    rwa [leftIndex] at eq
  have offArcs (s : Fin (headSize+1)) (t : Fin (tailSize+1)) :
      head.arc s ≠ tail.arc t :=
    separate ⟨0+s.val,by have h := s.isLt; omega⟩
      (by change 0+s.val < m; have h := s.isLt; omega) ⟨j.val+t.val,by have h := t.isLt; omega⟩
  let joined := head.splice tail noCross offArcs
  have last : joined.arc (Fin.last (headSize+1+tailSize)) = tail.arc (Fin.last tailSize) :=
    head.splice_final_arc tail noCross offArcs
  exact existing_river_excludes_detour free original joined
    (by dsimp [headSize,tailSize]; omega) (by simpa only [last] using tailMode)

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
  exact (existing_river_excludes_first_detour_contact free original left right short mode m mFit j
    touch beforeFinal
    (fun s earlier fit t eq => Nat.find_min someTouch earlier ⟨fit,t,eq⟩)
    (fun s _ => separate s)).elim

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


private def ComparisonDetour.redirectFinish {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    {v u w : V} {d : ℕ} (detour : ComparisonDetour rows i v u d)
    (fresh : ∀ j : Fin (d+1), detour.vertex j.castSucc ≠ w)
    (lastStep : Before rows (detour.arc (Fin.last d))
      (detour.vertex (Fin.last d).castSucc) w) : ComparisonDetour rows i v w d := by
  let vertex : Fin (d+2) → V := Fin.snoc (fun j => detour.vertex j.castSucc) w
  refine ⟨vertex,detour.arc,?_,by simp [vertex],?_,detour.distinctArcs,detour.offRiver,?_⟩
  · have zero : (0 : Fin (d+2)) = (0 : Fin (d+1)).castSucc := Fin.ext rfl
    calc
      vertex 0 = vertex (0 : Fin (d+1)).castSucc := congrArg vertex zero
      _ = detour.vertex (0 : Fin (d+1)).castSucc := by simp only [vertex,Fin.snoc_castSucc]
      _ = v := detour.atStart
  · intro j t same
    induction j using Fin.lastCases with
    | last =>
      induction t using Fin.lastCases with
      | last => rfl
      | cast t => exact (fresh t (by simpa only [vertex,Fin.snoc_last,Fin.snoc_castSucc] using same.symm)).elim
    | cast j =>
      induction t using Fin.lastCases with
      | last => exact (fresh j (by simpa only [vertex,Fin.snoc_last,Fin.snoc_castSucc] using same)).elim
      | cast t => exact detour.distinctVertices (by simpa only [vertex,Fin.snoc_castSucc] using same)
  · intro j
    by_cases final : j = Fin.last d
    · subst j
      simpa only [vertex,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using lastStep
    have less : j.val+1 < d+1 := by
      by_contra! h
      apply final
      exact Fin.ext (by have fits := j.isLt; change j.val = d; omega)
    let next : Fin (d+1) := ⟨j.val+1,less⟩
    have index : j.succ = next.castSucc := Fin.ext rfl
    simpa only [vertex,index,Fin.snoc_castSucc] using detour.step j

/-- If the first detour shares no label with the second through the
departure label of its first common supporting arc, the common row must put its
second-detour step before its first-detour step. Otherwise a comparison
on that row shortcuts the two detours into an existing prohibited bridge. -/
theorem first_shared_river_detour_row_runs_backwards {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (p : Fin (a+1)) (q : Fin (b+1)) (owner : left.arc p = right.arc q)
    (earliest : ∀ s : Fin (a+1), s.val < p.val → ∀ t, left.arc s ≠ right.arc t)
    (verticesSeparate : ∀ s : Fin (a+1), s.val ≤ p.val → ∀ t,
      left.vertex s.castSucc ≠ right.vertex t)
    (short : p.val+(b-q.val)+2 ≤ k)
    (mode : half = false ∨ right.arc (Fin.last b) < i) :
    Before rows (left.arc p) (right.vertex q.succ) (left.vertex p.castSucc) := by
  have finalOn : right.vertex q.succ ∈ rows (left.arc p) := owner.symm ▸ (right.step q).2.1
  refine (listBefore_total finalOn (left.step p).1 (verticesSeparate p le_rfl q.succ).symm).resolve_right ?_
  intro jump
  have pFits : 0+p.val ≤ a := by have h := p.isLt; omega
  let prefixDetour := (left.segment 0 p.val pFits).withEndpoints left.atStart rfl
  have firstArc (s : Fin (p.val+1)) : prefixDetour.arc s = left.arc ⟨s.val,by
      have sFit := s.isLt
      have pFit := p.isLt
      omega⟩ :=
    congrArg left.arc (Fin.ext (Nat.zero_add _))
  have firstVertex (s : Fin (p.val+1)) : prefixDetour.vertex s.castSucc =
      left.vertex (⟨s.val,by have sFit := s.isLt; have pFit := p.isLt; omega⟩ : Fin (a+1)).castSucc :=
    congrArg left.vertex (Fin.ext (Nat.zero_add _))
  have fresh (s : Fin (p.val+1)) : prefixDetour.vertex s.castSucc ≠ right.vertex q.succ := by
    rw [firstVertex]
    exact verticesSeparate _ (by have h := s.isLt; exact Nat.le_of_lt_succ h) _
  have lastSlotArc : prefixDetour.arc (Fin.last p.val) = left.arc p :=
    (firstArc _).trans (congrArg left.arc (Fin.ext rfl))
  have lastSlotVertex : prefixDetour.vertex (Fin.last p.val).castSucc = left.vertex p.castSucc :=
    (firstVertex _).trans (congrArg left.vertex (Fin.ext rfl))
  let changed := prefixDetour.redirectFinish fresh (by rwa [lastSlotArc,lastSlotVertex])
  have changedArc (s : Fin (p.val+1)) : changed.arc s = prefixDetour.arc s := rfl
  have changedVertex (s : Fin (p.val+1)) : changed.vertex s.castSucc = prefixDetour.vertex s.castSucc := by
    simp only [changed,ComparisonDetour.redirectFinish,Fin.snoc_castSucc]
  by_cases final : q = Fin.last b
  · have hit : q.succ = Fin.last (b+1) := by rw [final,Fin.succ_last]
    let whole := changed.withEndpoints rfl (by simpa only [hit] using right.atFinish)
    have finalArc : whole.arc (Fin.last p.val) = right.arc (Fin.last b) :=
      (changedArc _).trans (lastSlotArc.trans (owner.trans (congrArg right.arc final)))
    have fits : p.val+2 ≤ k := by omega
    exact existing_river_excludes_detour free oldRiver whole fits (by simpa only [finalArc] using mode)
  let offset := q.val+1
  have lt : offset ≤ b := by
    by_contra! bad
    apply final
    exact Fin.ext (by change q.val = b; have h := q.isLt; dsimp [offset] at bad; omega)
  let tailSize := b-offset
  have tailFits : offset+tailSize=b := by dsimp [tailSize]; omega
  let tail : ComparisonDetour rows i (right.vertex q.succ) u tailSize :=
    (right.segment offset tailSize tailFits.le).withEndpoints rfl (by
      have index : (⟨offset+(tailSize+1),by omega⟩ : Fin (b+2)) = Fin.last (b+1) :=
        Fin.ext (by change offset+(tailSize+1)=b+1; omega)
      simpa only [index] using right.atFinish)
  have tailFinal : tail.arc (Fin.last tailSize) = right.arc (Fin.last b) :=
    congrArg right.arc (Fin.ext tailFits)
  have noCross (s : Fin (p.val+1)) (t : Fin (tailSize+2)) :
      changed.vertex s.castSucc ≠ tail.vertex t := by
    rw [changedVertex,firstVertex]
    exact verticesSeparate _ (Nat.le_of_lt_succ s.isLt) ⟨offset+t.val,by have h := t.isLt; omega⟩
  have offArcs (s : Fin (p.val+1)) (t : Fin (tailSize+1)) : changed.arc s ≠ tail.arc t := by
    rw [changedArc,firstArc]
    let rightSlot : Fin (b+1) := ⟨offset+t.val,by have h := t.isLt; omega⟩
    change left.arc ⟨s.val,_⟩ ≠ right.arc rightSlot
    have le : s.val ≤ p.val := by have h := s.isLt; omega
    rcases lt_or_eq_of_le le with before | equal
    · exact earliest _ before rightSlot
    · have slot : (⟨s.val,by have h := p.isLt; omega⟩ : Fin (a+1)) = p := Fin.ext equal
      rw [slot,owner]
      intro same
      have impossible := congrArg Fin.val (right.distinctArcs same)
      change q.val = q.val+1+t.val at impossible
      omega
  let joined := changed.splice tail noCross offArcs
  have finalArc : joined.arc (Fin.last (p.val+1+tailSize)) = right.arc (Fin.last b) :=
    (changed.splice_final_arc tail noCross offArcs).trans tailFinal
  exact existing_river_excludes_detour free oldRiver joined
    (by dsimp [tailSize,offset]; omega) (by simpa only [finalArc] using mode)


/-- With no overlap of labels away from the junction, there is an
earliest shared supporting row, and that row orders the two steps
backwards. This holds in both bridge modes. -/
theorem conflicting_river_detours_with_disjoint_labels_share_backward_row
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (verticesSeparate : ∀ s : Fin (a+1), ∀ t, left.vertex s.castSucc ≠ right.vertex t)
    (short : a+b+3 ≤ k) (mode : half = false ∨ right.arc (Fin.last b) < i) :
    ∃ p q, left.arc p = right.arc q ∧
      (∀ s : Fin (a+1), s.val < p.val → ∀ t, left.arc s ≠ right.arc t) ∧
      Before rows (left.arc p) (right.vertex q.succ) (left.vertex p.castSucc) := by
  classical
  have shared : ∃ p q, left.arc p = right.arc q := by
    obtain common | ⟨t,terminal,_,_,_,nonFinal⟩ :=
      conflicting_river_detours_share_row_or_late_terminal free oldRiver left right short mode
    · exact common
    let s : Fin (a+1) := ⟨t.val+1,by omega⟩
    exact (verticesSeparate s (Fin.last (b+1)) (terminal.trans right.atFinish.symm)).elim
  let hits (n : ℕ) := ∃ fits : n<a+1, ∃ q, left.arc ⟨n,fits⟩ = right.arc q
  have existsHit : ∃ n, hits n := by
    obtain ⟨p,q,same⟩ := shared
    exact ⟨p.val,p.isLt,q,same⟩
  obtain ⟨place,q,same⟩ := Nat.find_spec existsHit
  let p : Fin (a+1) := ⟨Nat.find existsHit,place⟩
  have earliest (s : Fin (a+1)) (before : s.val < p.val) (t : Fin (b+1)) :
      left.arc s ≠ right.arc t := fun eq => Nat.find_min existsHit before ⟨s.isLt,t,eq⟩
  have shortcutFit : p.val+(b-q.val)+2 ≤ k := by have h := p.isLt; omega
  exact ⟨p,q,same,earliest,first_shared_river_detour_row_runs_backwards free oldRiver left right
    p q same earliest (fun s _ => verticesSeparate s) shortcutFit mode⟩

private theorem ComparisonDetour.suffix_forbids_river {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x : V} {a : ℕ}
    (detour : ComparisonDetour rows i v x a) (offset : ℕ) (nonFinal : offset ≤ a)
    (short : a+2 ≤ k) (mode : half = false ∨ detour.arc (Fin.last a) < i) :
    forbiddenRiverComparison half k rows i (detour.vertex ⟨offset,by omega⟩) x := by
  let q := a-offset
  have fit : offset+q=a := by dsimp [q]; omega
  let suffix : ComparisonDetour rows i (detour.vertex ⟨offset,by omega⟩) x q :=
    (detour.segment offset q fit.le).withEndpoints rfl (by
      have index : (⟨offset+(q+1),by omega⟩ : Fin (a+2)) = Fin.last (a+1) :=
        Fin.ext (by change offset+(q+1)=a+1; omega)
      simpa only [index] using detour.atFinish)
  have last : suffix.arc (Fin.last q) = detour.arc (Fin.last a) :=
    congrArg detour.arc (Fin.ext fit)
  exact ⟨q,by dsimp [q]; omega,suffix,by simpa only [last] using mode⟩

/-- A late-terminal event for one incompatible pair forces an
equal-endpoint conflict. One may therefore choose a conflicting pair
with the following alternative, which has no late-terminal case. -/
theorem blocked_insertion_arc_or_shared_river_row {I V : Type*} [LinearOrder I] [DecidableEq V]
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
            (k < a+b+3 ∨ ∃ j t, left.arc j = right.arc t)) := by
  obtain ⟨u,hu,v,hv,order,outward,inward,roles⟩ :=
    blocked_insertion_arc_or_river_obstructions simple free missing noPosition
  rcases roles with arcOut | arcIn | same | ⟨a,b,shortA,shortB,left,right,modeA,modeB,cases⟩
  · exact ⟨u,hu,v,hv,order,outward,inward,Or.inl arcOut⟩
  · exact ⟨u,hu,v,hv,order,outward,inward,Or.inr (Or.inl arcIn)⟩
  · exact ⟨u,hu,v,hv,order,outward,inward,Or.inr (Or.inr (Or.inl same))⟩
  rcases cases with tooLong | shared | ⟨t,arrives,_,_,_,nonFinal⟩
  · exact ⟨u,hu,v,hv,order,outward,inward,Or.inr (Or.inr (Or.inr
      ⟨a,b,shortA,shortB,left,right,modeA,modeB,Or.inl tooLong⟩))⟩
  · exact ⟨u,hu,v,hv,order,outward,inward,Or.inr (Or.inr (Or.inr
      ⟨a,b,shortA,shortB,left,right,modeA,modeB,Or.inr shared⟩))⟩
  · have river := left.suffix_forbids_river (t.val+1) (by omega) shortA modeA
    have forbidden : forbiddenAddedComparison half k rows i u x :=
      (forbiddenAddedComparison_iff_river_or_arc free).mpr (Or.inl (arrives ▸ river))
    exact ⟨u,hu,u,hu,le_rfl,outward,forbidden,Or.inr (Or.inr (Or.inl rfl))⟩

/-- If the first short detour avoids the old river's terminal, the
earliest shared supporting row must order the two steps backwards. -/
theorem conflicting_river_detours_share_backward_row_of_terminal_outside
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k)
    (modeB : half = false ∨ right.arc (Fin.last b) < i)
    (terminalOutside : ∀ j, left.vertex j ≠ u) :
    ∃ p q, left.arc p = right.arc q ∧
      (∀ s : Fin (a+1), s.val < p.val → ∀ t, left.arc s ≠ right.arc t) ∧
      (∀ s : Fin (a+1), s.val ≤ p.val → ∀ t, left.vertex s.castSucc ≠ right.vertex t) ∧
      Before rows (left.arc p) (right.vertex q.succ) (left.vertex p.castSucc) := by
  classical
  have shared : ∃ p q, left.arc p = right.arc q := by
    obtain common | ⟨t,terminal,_,_,_,_⟩ :=
      conflicting_river_detours_share_row_or_late_terminal free oldRiver left right short modeB
    · exact common
    · exact (terminalOutside t.succ terminal).elim
  let hits (n : ℕ) := ∃ fits : n<a+1, ∃ q, left.arc ⟨n,fits⟩ = right.arc q
  have existsHit : ∃ n, hits n := by
    obtain ⟨p,q,same⟩ := shared
    exact ⟨p.val,p.isLt,q,same⟩
  obtain ⟨place,q,same⟩ := Nat.find_spec existsHit
  let p : Fin (a+1) := ⟨Nat.find existsHit,place⟩
  have earliest (s : Fin (a+1)) (before : s.val < p.val) (t : Fin (b+1)) :
      left.arc s ≠ right.arc t := fun eq => Nat.find_min existsHit before ⟨s.isLt,t,eq⟩
  have verticesSeparate (s : Fin (a+1)) (earlier : s.val ≤ p.val) (t : Fin (b+2)) :
      left.vertex s.castSucc ≠ right.vertex t := by
    intro equal
    let touches (m : ℕ) := ∃ fits : m<a+2, ∃ j, left.vertex ⟨m,fits⟩ = right.vertex j
    have someTouch : ∃ m, touches m := ⟨s.val,by have h := s.isLt; omega,t,equal⟩
    obtain ⟨mFit,j,touch⟩ := Nat.find_spec someTouch
    have mBefore : Nat.find someTouch ≤ p.val :=
      (Nat.find_min' someTouch ⟨by have h := s.isLt; omega,t,equal⟩).trans earlier
    have beforeFinal : j.val ≤ b := by
      by_contra! late
      have last : j = Fin.last (b+1) := Fin.ext (by change j.val = b+1; have h := j.isLt; omega)
      exact terminalOutside ⟨Nat.find someTouch,mFit⟩ (touch.trans (last ▸ right.atFinish))
    exact existing_river_excludes_first_detour_contact free oldRiver left right short modeB
      (Nat.find someTouch) mFit j touch beforeFinal
      (fun m early fit r eq => Nat.find_min someTouch early ⟨fit,r,eq⟩)
      (fun r early => earliest r (early.trans_le mBefore))
  have shortcutFit : p.val+(b-q.val)+2 ≤ k := by have h := p.isLt; omega
  exact ⟨p,q,same,earliest,verticesSeparate,first_shared_river_detour_row_runs_backwards free oldRiver
    left right p q same earliest verticesSeparate shortcutFit modeB⟩

/-- When the upper endpoint of an insertion conflict has no opposite
forbidden comparison, its two short river detours share a supporting
row. At the first common row, the second detour's arrival label
precedes the first detour's departure label. No disjointness assumption
on the two detours' labels is needed. -/
theorem conflicting_river_detours_share_backward_row_of_no_reverse_blocker
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (modeA : half = false ∨ left.arc (Fin.last a) < i)
    (modeB : half = false ∨ right.arc (Fin.last b) < i)
    (noReverse : ¬ forbiddenAddedComparison half k rows i u x) :
    ∃ p q, left.arc p = right.arc q ∧
      (∀ s : Fin (a+1), s.val < p.val → ∀ t, left.arc s ≠ right.arc t) ∧
      (∀ s : Fin (a+1), s.val ≤ p.val → ∀ t, left.vertex s.castSucc ≠ right.vertex t) ∧
      Before rows (left.arc p) (right.vertex q.succ) (left.vertex p.castSucc) := by
  have terminalOutside (j : Fin (a+2)) : left.vertex j ≠ u := by
    intro hit
    by_cases early : j.val ≤ a
    · have suffix := left.suffix_forbids_river (k := k) j.val early (by omega) modeA
      exact noReverse ((forbiddenAddedComparison_iff_river_or_arc free).mpr (Or.inl (hit ▸ suffix)))
    · have last : j = Fin.last (a+1) := Fin.ext (by change j.val = a+1; have h := j.isLt; omega)
      have eq : x = u := left.atFinish.symm.trans (last ▸ hit)
      have impossible := congrArg Fin.val (right.distinctVertices
        (right.atStart.trans (eq.trans right.atFinish.symm)))
      change 0 = b+1 at impossible
      omega
  exact conflicting_river_detours_share_backward_row_of_terminal_outside free oldRiver left right
    short modeB terminalOutside

end OnlineReachabilityPreservers
