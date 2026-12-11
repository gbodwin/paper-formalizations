import OnlineReachabilityPreservers.IncidenceDirectedComparisonSplicing
import OnlineReachabilityPreservers.HalfSixDisjointTriangles
import Mathlib.Combinatorics.Quiver.Path

/-! Short directed cycles forced by conflicting river detours. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- A comparison arrow carries its original supporting row. -/
@[instance_reducible] def comparisonQuiver {I V : Type*} [DecidableEq V] (rows : I → List V) : Quiver V :=
  ⟨fun u v => {r : I // Before rows r u v}⟩

/-- Every arrow and label of this path belongs to the prescribed
supports. -/
def comparisonPathWithin {I V : Type*} [DecidableEq V] {rows : I → List V}
    (useLabel : V → Prop) (useRow : I → Prop) :
    {u v : V} → @Quiver.Path V (comparisonQuiver rows) u v → Prop :=
  fun {u v} path => @Quiver.Path.rec V (comparisonQuiver rows) u
    (fun _ _ => Prop) (useLabel u)
    (fun {_ endLabel} _ edge inside => inside ∧ useRow edge.val ∧ useLabel endLabel) v path

private theorem comparisonPathWithin_comp {I V : Type*} [DecidableEq V] {rows : I → List V}
    {useLabel : V → Prop} {useRow : I → Prop} {u v w : V}
    (p : @Quiver.Path V (comparisonQuiver rows) u v) (q : @Quiver.Path V (comparisonQuiver rows) v w)
    (hp : comparisonPathWithin useLabel useRow p) (hq : comparisonPathWithin useLabel useRow q) :
    comparisonPathWithin useLabel useRow (@Quiver.Path.comp V (comparisonQuiver rows) u v w p q) := by
  induction q with
  | nil => exact hp
  | cons initial edge ih => exact ⟨ih hq.1,hq.2.1,hq.2.2⟩

private theorem comparisonPathWithin_all {I V : Type*} [DecidableEq V] {rows : I → List V}
    {u v : V} (w : @Quiver.Path V (comparisonQuiver rows) u v) :
    comparisonPathWithin (fun _ => True) (fun _ => True) w := by
  induction w with
  | nil => exact True.intro
  | cons initial edge ih => exact ⟨ih,True.intro,True.intro⟩

private theorem comparison_walk_between_positions {I V : Type*} [DecidableEq V]
    {rows : I → List V} {n : ℕ} (vertex : Fin (n+1) → V) (row : Fin n → I)
    (step : ∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ))
    {useLabel : V → Prop} {useRow : I → Prop}
    (labels : ∀ j, useLabel (vertex j)) (owners : ∀ j, useRow (row j))
    (lo hi : Fin (n+1)) (ordered : lo.val ≤ hi.val) :
    letI : Quiver V := comparisonQuiver rows
    ∃ w : Quiver.Path (vertex lo) (vertex hi),
      w.length = hi.val-lo.val ∧ comparisonPathWithin useLabel useRow w := by
  let _ : Quiver V := comparisonQuiver rows
  have fromLength (span : ℕ) (fits : lo.val+span < n+1) :
      ∃ w : Quiver.Path (vertex lo) (vertex ⟨lo.val+span,fits⟩),
        w.length = span ∧ comparisonPathWithin useLabel useRow w := by
    induction span with
    | zero => exact ⟨Quiver.Path.nil,rfl,labels lo⟩
    | succ span ih =>
      have previous : lo.val+span < n+1 := by omega
      obtain ⟨initial,size,inside⟩ := ih previous
      let t : Fin n := ⟨lo.val+span,by omega⟩
      let jump : (vertex ⟨lo.val+span,previous⟩ ⟶ vertex ⟨lo.val+(span+1),fits⟩) :=
        ⟨row t,step t⟩
      exact ⟨initial.cons jump,by simp only [Quiver.Path.length_cons,size],inside,owners t,labels _⟩
  have endIndex : lo.val+(hi.val-lo.val) = hi.val := by omega
  have bound : lo.val+(hi.val-lo.val) < n+1 := by rw [endIndex]; exact hi.isLt
  have walk := fromLength (hi.val-lo.val) bound
  change ∃ w : Quiver.Path (vertex lo) (vertex ⟨lo.val+(hi.val-lo.val),bound⟩),
    w.length = hi.val-lo.val ∧ comparisonPathWithin useLabel useRow w at walk
  rwa [show (⟨lo.val+(hi.val-lo.val),bound⟩ : Fin (n+1)) = hi from Fin.ext endIndex] at walk

/-- The labels that occur in the detour, including its endpoints. -/
def ComparisonDetour.UsesLabel {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i : I} {v u : V} {d : ℕ} (detour : ComparisonDetour rows i v u d) (label : V) : Prop :=
  ∃ j, detour.vertex j = label

/-- The supporting rows of the detour. -/
def ComparisonDetour.UsesRow {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i : I} {v u : V} {d : ℕ} (detour : ComparisonDetour rows i v u d) (row : I) : Prop :=
  ∃ j, detour.arc j = row

private theorem ComparisonDetour.has_comparison_subwalk {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i : I} {v u : V} {d : ℕ} (detour : ComparisonDetour rows i v u d)
    (lo : Fin (d+2)) (span : ℕ) (fits : lo.val+span < d+2)
    {useLabel : V → Prop} {useRow : I → Prop}
    (labels : ∀ j, useLabel (detour.vertex j)) (owners : ∀ j, useRow (detour.arc j)) :
    letI : Quiver V := comparisonQuiver rows
    ∃ w : Quiver.Path (detour.vertex lo) (detour.vertex ⟨lo.val+span,fits⟩),
      w.length = span ∧ comparisonPathWithin useLabel useRow w := by
  let _ : Quiver V := comparisonQuiver rows
  let hi : Fin (d+2) := ⟨lo.val+span,fits⟩
  have ordered : lo.val ≤ hi.val := Nat.le_add_right _ _
  obtain ⟨w,length,inside⟩ :=
    comparison_walk_between_positions detour.vertex detour.arc detour.step labels owners lo hi ordered
  exact ⟨w,length.trans (by change lo.val+span-lo.val=span; omega),inside⟩

private theorem ComparisonDetour.has_comparison_suffix {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i : I} {v u : V} {d : ℕ} (detour : ComparisonDetour rows i v u d)
    (lo : Fin (d+2)) {useLabel : V → Prop} {useRow : I → Prop}
    (labels : ∀ j, useLabel (detour.vertex j)) (owners : ∀ j, useRow (detour.arc j)) :
    letI : Quiver V := comparisonQuiver rows
    ∃ w : Quiver.Path (detour.vertex lo) u, w.length = d+1-lo.val ∧ comparisonPathWithin useLabel useRow w := by
  let _ : Quiver V := comparisonQuiver rows
  have fit : lo.val+(d+1-lo.val) < d+2 := by
    have h := lo.isLt
    omega
  have last : (⟨lo.val+(d+1-lo.val),fit⟩ : Fin (d+2)) = Fin.last (d+1) :=
    Fin.ext (by change lo.val+(d+1-lo.val)=d+1; have h := lo.isLt; omega)
  have walk := detour.has_comparison_subwalk lo (d+1-lo.val) fit labels owners
  change ∃ w : Quiver.Path (detour.vertex lo) (detour.vertex ⟨lo.val+(d+1-lo.val),fit⟩),
    w.length = d+1-lo.val ∧ comparisonPathWithin useLabel useRow w at walk
  rwa [last,detour.atFinish] at walk

/-- A backward common row creates a closed directed comparison walk
within the original family, by going through the insertion label and
then taking one comparison on the common row. -/
theorem ComparisonDetour.exists_directed_return_of_backward_row {I V : Type*} [DecidableEq V]
    {rows : I → List V} {i : I} {v x u : V} {a b : ℕ}
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (p : Fin (a+1)) (q : Fin (b+1)) (owner : left.arc p = right.arc q)
    (backward : Before rows (left.arc p) (right.vertex q.succ) (left.vertex p.castSucc)) :
    letI : Quiver V := comparisonQuiver rows
    ∃ w : Quiver.Path (left.vertex p.succ) (left.vertex p.succ), w.length = a-p.val+q.val+1 ∧
      comparisonPathWithin (fun z => left.UsesLabel z ∨ right.UsesLabel z)
        (fun r => left.UsesRow r ∨ right.UsesRow r) w := by
  let _ : Quiver V := comparisonQuiver rows
  let useLabel := fun z => left.UsesLabel z ∨ right.UsesLabel z
  let useRow := fun r => left.UsesRow r ∨ right.UsesRow r
  obtain ⟨tail,tailSize,tailWithin⟩ := left.has_comparison_suffix p.succ
    (useLabel := useLabel) (useRow := useRow) (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inl ⟨j,rfl⟩)
  change tail.length = a+1-(p.val+1) at tailSize
  have tailLength : tail.length = a-p.val := by omega
  have rightFit : (0 : Fin (b+2)).val+q.val < b+2 := by have h := q.isLt; simp only [Fin.val_zero]; omega
  have rightStart : (⟨(0 : Fin (b+2)).val+q.val,rightFit⟩ : Fin (b+2)) = q.castSucc :=
    Fin.ext (by simp only [Fin.val_zero,Nat.zero_add,Fin.val_castSucc])
  obtain ⟨head,headSize,headWithin⟩ :
      ∃ w : Quiver.Path x (right.vertex q.castSucc), w.length = q.val ∧ comparisonPathWithin useLabel useRow w := by
    have walk := right.has_comparison_subwalk 0 q.val rightFit (useLabel := useLabel) (useRow := useRow)
      (fun j => Or.inr ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩)
    change ∃ w : Quiver.Path (right.vertex 0) (right.vertex ⟨(0 : Fin (b+2)).val+q.val,rightFit⟩),
      w.length = q.val ∧ comparisonPathWithin useLabel useRow w at walk
    rwa [rightStart,right.atStart] at walk
  have rightOwned : Before rows (left.arc p) (right.vertex q.castSucc) (right.vertex q.succ) :=
    owner.symm ▸ right.step q
  have back : Before rows (left.arc p) (right.vertex q.castSucc) (left.vertex p.succ) :=
    ⟨rightOwned.1,(left.step p).2.1,rightOwned.2.2.trans (backward.2.2.trans (left.step p).2.2)⟩
  let link : (right.vertex q.castSucc ⟶ left.vertex p.succ) := ⟨left.arc p,back⟩
  refine ⟨(tail.comp head).cons link,?_,
    comparisonPathWithin_comp tail head tailWithin headWithin,Or.inl ⟨p,rfl⟩,Or.inl ⟨p.succ,rfl⟩⟩
  simp only [Quiver.Path.length_cons,Quiver.Path.length_comp,tailLength,headSize]


private theorem comparison_closed_walk_length_ne_one {I V : Type*} [DecidableEq V]
    {rows : I → List V} {x : V} (walk : @Quiver.Path V (comparisonQuiver rows) x x) :
    @Quiver.Path.length V (comparisonQuiver rows) x x walk ≠ 1 := by
  let _ : Quiver V := comparisonQuiver rows
  cases walk with
  | nil => simp
  | cons prior edge =>
    intro one
    have zero : prior.length = 0 := Nat.add_right_cancel one
    exact listBefore_ne edge.property (prior.eq_of_length_zero zero).symm

/-- Short river certificates at a strict insertion conflict force a
directed closed walk, of length between two and two below the cutoff.
If the first detour visits the old river's terminal, use its suffix
and the second detour. Otherwise use the backward shared row. -/
theorem conflicting_river_detours_exist_short_directed_return
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (modeB : half = false ∨ right.arc (Fin.last b) < i) :
    letI : Quiver V := comparisonQuiver rows
    ∃ z : V, ∃ walk : Quiver.Path z z, 2 ≤ walk.length ∧ walk.length+2 ≤ k ∧
      comparisonPathWithin (fun z => left.UsesLabel z ∨ right.UsesLabel z)
        (fun r => left.UsesRow r ∨ right.UsesRow r) walk := by
  let _ : Quiver V := comparisonQuiver rows
  by_cases terminal : ∃ j, left.vertex j = u
  · obtain ⟨j,hit⟩ := terminal
    have jPos : 0 < j.val := by
      by_contra! h
      have atStart : j = 0 := Fin.ext (by change j.val=0; omega)
      exact listBefore_ne oldRiver (left.atStart.symm.trans (atStart ▸ hit))
    let useLabel := fun z => left.UsesLabel z ∨ right.UsesLabel z
    let useRow := fun r => left.UsesRow r ∨ right.UsesRow r
    obtain ⟨tail,tailSize,tailWithin⟩ :
        ∃ w : Quiver.Path u x, w.length = a+1-j.val ∧ comparisonPathWithin useLabel useRow w := by
      have suffix := left.has_comparison_suffix j (useLabel := useLabel) (useRow := useRow)
        (fun s => Or.inl ⟨s,rfl⟩) (fun s => Or.inl ⟨s,rfl⟩)
      change ∃ w : Quiver.Path (left.vertex j) x, w.length = a+1-j.val ∧
        comparisonPathWithin useLabel useRow w at suffix
      rwa [hit] at suffix
    obtain ⟨head,headSize,headWithin⟩ :
        ∃ w : Quiver.Path x u, w.length = b+1 ∧ comparisonPathWithin useLabel useRow w := by
      have suffix := right.has_comparison_suffix 0 (useLabel := useLabel) (useRow := useRow)
        (fun s => Or.inr ⟨s,rfl⟩) (fun s => Or.inr ⟨s,rfl⟩)
      change ∃ w : Quiver.Path (right.vertex 0) u, w.length = b+1 ∧
        comparisonPathWithin useLabel useRow w at suffix
      rwa [right.atStart] at suffix
    let walk := tail.comp head
    have size : walk.length = (a+1-j.val)+(b+1) := by
      simp only [walk,Quiver.Path.length_comp,tailSize,headSize]
    have notOne := comparison_closed_walk_length_ne_one walk
    exact ⟨u,walk,by omega,by omega,comparisonPathWithin_comp _ _ tailWithin headWithin⟩
  · obtain ⟨p,q,same,_,_,backward⟩ :=
      conflicting_river_detours_share_backward_row_of_terminal_outside free oldRiver left right
        short modeB (fun j eq => terminal ⟨j,eq⟩)
    obtain ⟨walk,size,inside⟩ := left.exists_directed_return_of_backward_row right p q same backward
    have notOne := comparison_closed_walk_length_ne_one walk
    have qFit := q.isLt
    exact ⟨left.vertex p.succ,walk,by omega,by omega,inside⟩

/-- A directed cycle of strict comparisons, with distinct labels up to
the repeated endpoint and distinct supporting rows. -/
structure DirectedComparisonCycle {I V : Type*} [DecidableEq V] (rows : I → List V) (n : ℕ) where
  vertex : Fin (n+1) → V
  row : Fin n → I
  positive : 0 < n
  closed : vertex 0 = vertex (Fin.last n)
  distinctVertices : Function.Injective (fun j => vertex (Fin.castSucc j))
  distinctRows : Function.Injective row
  step : ∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ)

private theorem comparison_path_has_positions {I V : Type*} [DecidableEq V]
    {rows : I → List V} {u v : V} (w : @Quiver.Path V (comparisonQuiver rows) u v)
    {useLabel : V → Prop} {useRow : I → Prop} (within : comparisonPathWithin useLabel useRow w) :
    letI : Quiver V := comparisonQuiver rows
    ∃ vertex : Fin (w.length+1) → V, ∃ row : Fin w.length → I,
      vertex 0 = u ∧ vertex (Fin.last w.length) = v ∧
      (∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ)) ∧
      (∀ j, useLabel (vertex j)) ∧ (∀ j, useRow (row j)) := by
  let _ : Quiver V := comparisonQuiver rows
  induction w with
  | nil =>
    exact ⟨fun _ => u,Fin.elim0,rfl,rfl,by intro j; exact Fin.elim0 j,
      fun _ => within,by intro j; exact Fin.elim0 j⟩
  | @cons s t before edge ih =>
    obtain ⟨vertex,row,atStart,atEnd,step,labels,owners⟩ := ih within.1
    let newVertex : Fin (before.length+1+1) → V := Fin.snoc vertex t
    let newRow : Fin (before.length+1) → I := Fin.snoc row edge.val
    refine ⟨newVertex,newRow,?_,Fin.snoc_last _ _,?_,?_,?_⟩
    · exact (Fin.snoc_castSucc _ _ 0).trans atStart
    · intro j
      induction j using Fin.lastCases with
      | last =>
        have first : Before rows edge.val (vertex (Fin.last before.length)) t := by
          simpa only [atEnd] using edge.property
        have start : newVertex (Fin.last before.length).castSucc = vertex (Fin.last before.length) :=
          Fin.snoc_castSucc _ _ _
        have finish : newVertex (Fin.last before.length).succ = t := by
          rw [Fin.succ_last]
          exact Fin.snoc_last _ _
        have owner : newRow (Fin.last before.length) = edge.val := Fin.snoc_last _ _
        change Before rows (newRow (Fin.last before.length))
          (newVertex (Fin.last before.length).castSucc) (newVertex (Fin.last before.length).succ)
        rwa [owner,start,finish]
      | cast j =>
        have right : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        have start : newVertex j.castSucc.castSucc = vertex j.castSucc := Fin.snoc_castSucc _ _ _
        have finish : newVertex j.castSucc.succ = vertex j.succ :=
          (congrArg newVertex right).trans (Fin.snoc_castSucc _ _ _)
        have owner : newRow j.castSucc = row j := Fin.snoc_castSucc _ _ _
        change Before rows (newRow j.castSucc) (newVertex j.castSucc.castSucc) (newVertex j.castSucc.succ)
        rw [owner,start,finish]
        exact step j
    · intro j
      induction j using Fin.lastCases with
      | last =>
        have eq : newVertex (Fin.last (before.length+1)) = t := Fin.snoc_last _ _
        exact eq.symm ▸ within.2.2
      | cast j =>
        have eq : newVertex j.castSucc = vertex j := Fin.snoc_castSucc _ _ _
        exact eq.symm ▸ labels j
    · intro j
      induction j using Fin.lastCases with
      | last =>
        have eq : newRow (Fin.last before.length) = edge.val := Fin.snoc_last _ _
        exact eq.symm ▸ within.2.1
      | cast j =>
        have eq : newRow j.castSucc = row j := Fin.snoc_castSucc _ _ _
        exact eq.symm ▸ owners j

private theorem comparison_walk_shorter_if_repeated_row {I V : Type*} [DecidableEq V]
    {rows : I → List V} {n : ℕ} (vertex : Fin (n+1) → V) (row : Fin n → I)
    (step : ∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ))
    (closed : vertex 0 = vertex (Fin.last n)) (p q : Fin n) (pq : p.val < q.val)
    (same : row p = row q) {useLabel : V → Prop} {useRow : I → Prop}
    (labels : ∀ j, useLabel (vertex j)) (owners : ∀ j, useRow (row j)) :
    letI : Quiver V := comparisonQuiver rows
    ∃ z : V, ∃ walk : Quiver.Path z z, 0 < walk.length ∧ walk.length < n ∧
      comparisonPathWithin useLabel useRow walk := by
  let _ : Quiver V := comparisonQuiver rows
  have later : Before rows (row p) (vertex q.castSucc) (vertex q.succ) := same.symm ▸ step q
  by_cases forward : (rows (row p)).idxOf (vertex p.castSucc) < (rows (row p)).idxOf (vertex q.succ)
  · have leadFit : (0 : Fin (n+1)).val ≤ p.castSucc.val := Nat.zero_le _
    obtain ⟨lead,leadSize,leadInside⟩ :=
      comparison_walk_between_positions vertex row step labels owners 0 p.castSucc leadFit
    have tailFit : q.succ.val ≤ (Fin.last n).val := by
      change q.val+1 ≤ n
      exact q.isLt
    obtain ⟨tail,tailSize,tailInside⟩ :=
      comparison_walk_between_positions vertex row step labels owners q.succ (Fin.last n) tailFit
    let jump : (vertex p.castSucc ⟶ vertex q.succ) :=
      ⟨row p,(step p).1,later.2.1,forward⟩
    have existsWalk : ∃ walk : Quiver.Path (vertex 0) (vertex (Fin.last n)),
        walk.length = p.val+1+(n-(q.val+1)) ∧ comparisonPathWithin useLabel useRow walk := by
      refine ⟨(lead.cons jump).comp tail,?_,comparisonPathWithin_comp (lead.cons jump) tail ⟨leadInside,owners p,labels _⟩ tailInside⟩
      simp only [Quiver.Path.length_comp,Quiver.Path.length_cons,leadSize,tailSize,
        Fin.val_castSucc,Fin.val_zero,Nat.sub_zero,Fin.val_succ,Fin.val_last]
    rw [← closed] at existsWalk
    obtain ⟨walk,size,inside⟩ := existsWalk
    exact ⟨vertex 0,walk,by omega,by have h := q.isLt; omega,inside⟩
  · have backward : (rows (row p)).idxOf (vertex q.castSucc) < (rows (row p)).idxOf (vertex p.succ) :=
      later.2.2.trans ((le_of_not_gt forward).trans_lt (step p).2.2)
    have middleFit : p.succ.val ≤ q.castSucc.val := pq
    obtain ⟨middle,middleSize,middleInside⟩ :=
      comparison_walk_between_positions vertex row step labels owners p.succ q.castSucc middleFit
    let jump : (vertex q.castSucc ⟶ vertex p.succ) :=
      ⟨row p,later.1,(step p).2.1,backward⟩
    have size : (middle.cons jump).length = q.val-(p.val+1)+1 := by
      simp only [Quiver.Path.length_cons,middleSize,Fin.val_castSucc,Fin.val_succ]
    exact ⟨vertex p.succ,middle.cons jump,by omega,by have h := q.isLt; omega,
      middleInside,owners p,labels _⟩

/-- Every nonempty closed comparison walk gives a directed cycle
of no greater length in the same row family. Repeated labels can
be removed by taking a smaller closed subwalk. Repeated supporting
rows admit a strict shortcut in one of the two directions. -/
theorem exists_directed_comparison_cycle_within_closed_walk {I V : Type*} [DecidableEq V]
    {rows : I → List V} {z : V} (walk : @Quiver.Path V (comparisonQuiver rows) z z)
    (positive : 0 < @Quiver.Path.length V (comparisonQuiver rows) z z walk)
    {useLabel : V → Prop} {useRow : I → Prop} (within : comparisonPathWithin useLabel useRow walk) :
    letI : Quiver V := comparisonQuiver rows
    ∃ n, 2 ≤ n ∧ n ≤ walk.length ∧ ∃ cycle : DirectedComparisonCycle rows n,
      (∀ j, useLabel (cycle.vertex j)) ∧ (∀ j, useRow (cycle.row j)) := by
  classical
  let _ : Quiver V := comparisonQuiver rows
  let valid (n : ℕ) := 0<n ∧ ∃ z : V, ∃ w : Quiver.Path z z, w.length = n ∧
    comparisonPathWithin useLabel useRow w
  have candidate : ∃ n, valid n := ⟨walk.length,positive,z,walk,rfl,within⟩
  let n := Nat.find candidate
  have selected : valid n := Nat.find_spec candidate
  have minimal {z : V} (w : Quiver.Path z z) (pos : 0<w.length)
      (inside : comparisonPathWithin useLabel useRow w) : n ≤ w.length :=
    Nat.find_min' candidate ⟨pos,z,w,rfl,inside⟩
  obtain ⟨nonzero,first,w,size,inside⟩ := selected
  have two : 2 ≤ n := by
    have notOne := comparison_closed_walk_length_ne_one w
    omega
  have data := comparison_path_has_positions w inside
  change ∃ vertex : Fin (w.length+1) → V, ∃ row : Fin w.length → I,
    vertex 0 = first ∧ vertex (Fin.last w.length) = first ∧
    (∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ)) ∧
    (∀ j, useLabel (vertex j)) ∧ (∀ j, useRow (row j)) at data
  rw [size] at data
  obtain ⟨vertex,row,atStart,atFinish,step,labels,owners⟩ := data
  have closed : vertex 0 = vertex (Fin.last n) := atStart.trans atFinish.symm
  refine ⟨n,two,minimal walk positive within,⟨vertex,row,nonzero,closed,?_,?_,step⟩,labels,owners⟩
  · have different (p q : Fin n) (pq : p.val < q.val) : vertex p.castSucc ≠ vertex q.castSucc := by
      intro same
      have fit : p.castSucc.val ≤ q.castSucc.val := pq.le
      have part := comparison_walk_between_positions vertex row step labels owners p.castSucc q.castSucc fit
      change ∃ closedPart : Quiver.Path (vertex p.castSucc) (vertex q.castSucc),
        closedPart.length = q.val-p.val ∧ comparisonPathWithin useLabel useRow closedPart at part
      rw [← same] at part
      obtain ⟨closedPart,length,partInside⟩ := part
      have short := minimal closedPart (by omega) partInside
      have qFit := q.isLt
      omega
    intro p q same
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with before | after
    · exact different p q before same
    · exact different q p after same.symm
  · have different (p q : Fin n) (pq : p.val < q.val) : row p ≠ row q := by
      intro same
      obtain ⟨_,shorter,pos,bound,shorterInside⟩ :=
        comparison_walk_shorter_if_repeated_row vertex row step closed p q pq same labels owners
      exact (not_lt_of_ge (minimal shorter pos shorterInside)) bound
    intro p q same
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with before | after
    · exact different p q before same
    · exact different q p after same.symm

/-- Every nonempty closed comparison walk gives a directed cycle of
no greater length in the same row family. -/
theorem exists_directed_comparison_cycle_of_closed_walk {I V : Type*} [DecidableEq V]
    {rows : I → List V} {z : V} (walk : @Quiver.Path V (comparisonQuiver rows) z z)
    (positive : 0 < @Quiver.Path.length V (comparisonQuiver rows) z z walk) :
    letI : Quiver V := comparisonQuiver rows
    ∃ n, 2 ≤ n ∧ n ≤ walk.length ∧ Nonempty (DirectedComparisonCycle rows n) := by
  obtain ⟨n,two,shorter,cycle,_,_⟩ :=
    exists_directed_comparison_cycle_within_closed_walk walk positive (comparisonPathWithin_all walk)
  exact ⟨n,two,shorter,⟨cycle⟩⟩

/-- Two short river detours at a strict insertion conflict give
an original directed cycle of size at most the cutoff minus two. -/
theorem conflicting_river_detours_exist_short_directed_cycle
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (modeB : half = false ∨ right.arc (Fin.last b) < i) :
    ∃ n, 2 ≤ n ∧ n+2 ≤ k ∧ ∃ cycle : DirectedComparisonCycle rows n,
      (∀ j, left.UsesLabel (cycle.vertex j) ∨ right.UsesLabel (cycle.vertex j)) ∧
      (∀ j, (left.UsesRow (cycle.row j) ∨ right.UsesRow (cycle.row j)) ∧ cycle.row j ≠ i) := by
  let _ : Quiver V := comparisonQuiver rows
  obtain ⟨z,walk,two,small,within⟩ :=
    conflicting_river_detours_exist_short_directed_return free oldRiver left right short modeB
  obtain ⟨n,two',length,cycle,labels,owners⟩ :=
    exists_directed_comparison_cycle_within_closed_walk walk (by omega) within
  refine ⟨n,two',by omega,cycle,labels,fun j => ⟨owners j,?_⟩⟩
  rcases owners j with ⟨t,eq⟩ | ⟨t,eq⟩
  · exact fun bad => left.offRiver t (bad.symm.trans eq.symm)
  · exact fun bad => right.offRiver t (bad.symm.trans eq.symm)


/-- A two-step directed comparison cycle is a pair of opposite
comparisons on distinct rows. -/
theorem DirectedComparisonCycle.has_opposite_comparisons {I V : Type*} [DecidableEq V]
    {rows : I → List V} (cycle : DirectedComparisonCycle rows 2) :
    ∃ r s u v, r ≠ s ∧ Before rows r u v ∧ Before rows s v u := by
  have closed : cycle.vertex (2 : Fin 3) = cycle.vertex 0 := cycle.closed.symm
  have step : Before rows (cycle.row 1) (cycle.vertex 1) (cycle.vertex 2) := cycle.step (1 : Fin 2)
  rw [closed] at step
  exact ⟨cycle.row 0,cycle.row 1,cycle.vertex 0,cycle.vertex 1,
    cycle.distinctRows.ne (by decide : (0 : Fin 2) ≠ 1),cycle.step (0 : Fin 2),step⟩

/-- A three-step directed comparison cycle is a directed row triangle
of the kind used in the triangle repair lemmas. -/
def DirectedComparisonCycle.toDirectedRowTriangle {I V : Type*} [DecidableEq V]
    {rows : I → List V} (cycle : DirectedComparisonCycle rows 3) : DirectedRowTriangle rows := by
  have closed : cycle.vertex (3 : Fin 4) = cycle.vertex 0 := cycle.closed.symm
  have last : Before rows (cycle.row 2) (cycle.vertex 2) (cycle.vertex 3) := cycle.step (2 : Fin 3)
  rw [closed] at last
  exact DirectedRowTriangle.ofSteps
    (cycle.distinctRows.ne (by decide : (0 : Fin 3) ≠ 1))
    (cycle.distinctRows.ne (by decide : (0 : Fin 3) ≠ 2))
    (cycle.distinctRows.ne (by decide : (1 : Fin 3) ≠ 2))
    (cycle.step (0 : Fin 3)) (cycle.step (1 : Fin 3)) last

/-- Through cutoff five, the cycle forced by two short conflicting
river detours is an opposite comparison pair or a directed row triangle. -/
theorem conflicting_river_detours_opposite_pair_or_triangle_through_five
    {I V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {half : Bool} {k : ℕ} {i : I} {v x u : V} {a b : ℕ}
    (free : localOrderAdmissible half k rows) (oldRiver : Before rows i v u)
    (left : ComparisonDetour rows i v x a) (right : ComparisonDetour rows i x u b)
    (short : a+b+3 ≤ k) (small : k ≤ 5) (modeB : half = false ∨ right.arc (Fin.last b) < i) :
    (∃ r s u v, r ≠ s ∧ Before rows r u v ∧ Before rows s v u) ∨ Nonempty (DirectedRowTriangle rows) := by
  obtain ⟨n,two,length,cycle,_,_⟩ :=
    conflicting_river_detours_exist_short_directed_cycle free oldRiver left right short modeB
  have sizes : n = 2 ∨ n = 3 := by omega
  rcases sizes with eq | eq
  · exact Or.inl ((eq ▸ cycle : DirectedComparisonCycle rows 2).has_opposite_comparisons)
  · exact Or.inr ⟨(eq ▸ cycle : DirectedComparisonCycle rows 3).toDirectedRowTriangle⟩

/-- A reversed comparison between two positions of a directed chain
gives a directed cycle supported on the chain's labels and the rows of
the chain and the reversed comparison. -/
theorem comparison_cycle_of_backward_step_along_chain {I V : Type*} [DecidableEq V]
    {rows : I → List V} {n : ℕ} (vertex : Fin (n+1) → V) (row : Fin n → I)
    (step : ∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ))
    (first last : Fin (n+1)) (ordered : first < last) (other : I)
    (backward : Before rows other (vertex last) (vertex first)) :
    ∃ m, 2 ≤ m ∧ m ≤ last.val-first.val+1 ∧ ∃ cycle : DirectedComparisonCycle rows m,
      (∀ j, ∃ t, vertex t = cycle.vertex j) ∧
      (∀ j, cycle.row j = other ∨ ∃ t, row t = cycle.row j) := by
  let _ : Quiver V := comparisonQuiver rows
  let useLabel := fun v => ∃ t, vertex t = v
  let useRow := fun r => r = other ∨ ∃ t, row t = r
  obtain ⟨body,len,inside⟩ := comparison_walk_between_positions vertex row step
    (useLabel := useLabel) (useRow := useRow) (fun t => ⟨t,rfl⟩) (fun t => Or.inr ⟨t,rfl⟩) first last ordered.le
  let closing : (vertex last ⟶ vertex first) := ⟨other,backward⟩
  let walk := body.cons closing
  have size : walk.length = last.val-first.val+1 := by simp only [walk,Quiver.Path.length_cons,len]
  have insideWalk : comparisonPathWithin useLabel useRow walk :=
    ⟨inside,Or.inl rfl,⟨first,rfl⟩⟩
  obtain ⟨m,two,bound,cycle,labels,owners⟩ :=
    exists_directed_comparison_cycle_within_closed_walk walk (by omega) insideWalk
  exact ⟨m,two,by omega,cycle,labels,owners⟩

open Finset in
/-- A closed indexed chain of positive length gives a directed
comparison cycle of no greater length. -/
theorem exists_directed_comparison_cycle_of_indexed_return {I V : Type*} [DecidableEq V]
    {rows : I → List V} {n : ℕ} (vertex : Fin (n+1) → V) (row : Fin n → I)
    (step : ∀ j, Before rows (row j) (vertex j.castSucc) (vertex j.succ))
    (closed : vertex 0 = vertex (Fin.last n)) (positive : 0 < n) :
    ∃ m, 2 ≤ m ∧ m ≤ n ∧ Nonempty (DirectedComparisonCycle rows m) := by
  let _ : Quiver V := comparisonQuiver rows
  have witness := comparison_walk_between_positions vertex row step
    (useLabel := fun _ => True) (useRow := fun _ => True) (fun _ => True.intro) (fun _ => True.intro)
    0 (Fin.last n) (Fin.zero_le _)
  change ∃ w : Quiver.Path (vertex 0) (vertex (Fin.last n)), w.length = n-0 ∧ _ at witness
  rw [← closed] at witness
  obtain ⟨walk,size,_⟩ := witness
  obtain ⟨m,two,small,cycle⟩ := exists_directed_comparison_cycle_of_closed_walk walk (by omega)
  exact ⟨m,two,by omega,cycle⟩

end OnlineReachabilityPreservers
