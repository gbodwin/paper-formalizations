import OnlineReachabilityPreservers.CyclicIntersections
import Mathlib.Combinatorics.Quiver.Path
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

/-- Acyclicity in §2.2, with the original distinct rows and vertices.
The order can be read off an injective lexicographic key. -/
theorem no_cycle_iff_common_order {I V : Type*} [Fintype V] [LinearOrder V]
    (rows : I → List V) :
    (∀ n, IsEmpty (DirectedComparisonCycle rows n)) ↔
    ∃ key : V → ℕ ×ₗ V, Function.Injective key ∧
      ∀ i x y, Before rows i x y → key x < key y := by
  classical
  constructor
  · intro free
    let _ : Quiver V := comparisonQuiver rows
    let down (v : V) := Finset.univ.filter fun u => Nonempty (Quiver.Path u v)
    refine ⟨fun v => toLex ((down v).card,v), ?_, ?_⟩
    · intro x y eq
      exact congrArg (fun z : ℕ ×ₗ V => (ofLex z).2) eq
    intro i x y xy
    let edge : x ⟶ y := ⟨i,xy⟩
    have sub : down x ⊂ down y := by
      constructor
      · intro u hu
        obtain ⟨_,⟨path⟩⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨path.cons edge⟩⟩
      · intro rev
        have hy : y ∈ down y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨.nil⟩⟩
        obtain ⟨_,⟨path⟩⟩ := Finset.mem_filter.mp (rev hy)
        obtain ⟨n,_,_,⟨cycle⟩⟩ := exists_directed_comparison_cycle_of_closed_walk
          (path.cons edge) (by simp [Quiver.Path.length_cons])
        exact (free n).false cycle
    exact Prod.Lex.left _ _ (Finset.card_lt_card sub)
  · rintro ⟨key,_,increases⟩ n
    constructor
    intro c
    have strict : StrictMono (fun j => key (c.vertex j)) :=
      Fin.strictMono_iff_lt_succ.mpr (fun j => increases _ _ _ (c.step j))
    have endLt := strict (show (0 : Fin (n+1)) < Fin.last n from c.positive)
    exact (ne_of_lt endLt) (congrArg key c.closed)

end OnlineReachabilityPreservers
