import DirectedFlowCutGap.RelocatedReadList
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! Every successful list walk visits distinct heap addresses, including
the terminal nil cell. The current heap extent is a sufficient traversal
limit, even if the original read used a larger calculated limit. -/
namespace DirectedFlowCutGap.HeapSizedListRead

open DispatchCore RelocatedReadList

private inductive Spine {A : Type} (heap : Array Cell) (read : Nat → Option A) :
    Nat → List Nat → List A → Prop where
  | stop {root} : heap[root]? = some .nil → Spine heap read root [root] []
  | next {root head tail value addresses values} :
      heap[root]? = some (.pair head tail) → read head = some value →
      Spine heap read tail addresses values → Spine heap read root (root::addresses) (value::values)

private theorem spine_of_read {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {fuel root : Nat} {values : List A} (completed : readList heap read fuel root = some values) :
    ∃ addresses, Spine heap read root addresses values := by
  induction fuel generalizing root values with
  | zero => contradiction
  | succ fuel ih =>
    cases cell : heap[root]? with
    | none => simp [readList,cell] at completed
    | some item =>
      cases item with
      | flag => simp [readList,cell] at completed
      | nil =>
        simp only [readList, cell, Option.some.injEq] at completed
        subst values
        exact ⟨_,.stop cell⟩
      | pair head tail =>
        cases observed : read head with
        | none => simp [readList,cell,observed] at completed
        | some value =>
          cases continued : readList heap read fuel tail with
          | none => simp [readList,cell,observed,continued] at completed
          | some remaining =>
            simp only [readList,cell,observed,continued,Option.map_some,Option.some.injEq] at completed
            subst values
            obtain ⟨later,walk⟩ := ih continued
            exact ⟨root::later,.next cell observed walk⟩

private theorem spine_unique {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {root : Nat} {one two : List Nat} {xs ys : List A}
    (first : Spine heap read root one xs) (second : Spine heap read root two ys) : one = two := by
  induction first generalizing two ys with
  | stop stopped =>
    cases second with
    | stop => rfl
    | next continued => simp [stopped] at continued
  | next cell readHead next ih =>
    cases second with
    | stop stopped => simp [stopped] at cell
    | next cell' readHead' following =>
      have steps := Cell.pair.inj (Option.some.inj (cell.symm.trans cell'))
      rw [← steps.2] at following
      exact congrArg (List.cons _) (ih following)

private theorem spine_suffix {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {root address : Nat} {visited : List Nat} {values : List A} (walk : Spine heap read root visited values)
    (member : address ∈ visited) : ∃ rest out, Spine heap read address rest out ∧ rest.length ≤ visited.length := by
  induction walk with
  | @stop atRoot stop =>
    have same : address = atRoot := by simpa using member
    subst address
    exact ⟨_,_,.stop stop,le_rfl⟩
  | @next atRoot head tail value addresses values cell observe next ih =>
    rcases List.mem_cons.mp member with same | later
    · subst address
      exact ⟨_,_,.next cell observe next,le_rfl⟩
    · obtain ⟨rest,out,continued,narrow⟩ := ih later
      exact ⟨rest,out,continued,narrow.trans (Nat.le_succ _)⟩

private theorem spine_nodup {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {root : Nat} {addresses : List Nat} {values : List A} (walk : Spine heap read root addresses values) :
    addresses.Nodup := by
  induction walk with
  | stop => simp
  | @next atRoot head tail value addresses values cell observed later ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro repeated
    obtain ⟨rest,_,continued,narrow⟩ := spine_suffix later repeated
    have same := spine_unique (.next cell observed later) continued
    rw [← same,List.length_cons] at narrow
    omega

private theorem spine_addresses {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {root : Nat} {addresses : List Nat} {values : List A} (walk : Spine heap read root addresses values) :
    ∀ a ∈ addresses, a < heap.size := by
  induction walk with
  | @stop atRoot cell =>
    intro a listed
    obtain rfl := List.mem_singleton.mp listed
    by_contra notInside
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt notInside)] at cell
    contradiction
  | next cell _ _ ih =>
    intro a listed
    rcases List.mem_cons.mp listed with equal | later
    · subst a
      by_contra notInside
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt notInside)] at cell
      contradiction
    · exact ih a later

private theorem spine_replay {A : Type} {heap : Array Cell} {old new : Nat → Option A}
    {root : Nat} {addresses : List Nat} {values : List A} (walk : Spine heap old root addresses values)
    (preserved : ∀ a x, old a = some x → new a = some x) (fuel : Nat) (fits : addresses.length ≤ fuel) :
    readList heap new fuel root = some values := by
  induction walk generalizing fuel with
  | stop cell =>
    cases fuel with
    | zero => simp at fits
    | succ fuel => simp only [readList,cell]
  | next cell seen continued ih =>
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at fits
      simp only [readList,cell,preserved _ _ seen,ih fuel fits,Option.map_some]

/-- Successful redecoding works with the heap extent replacing the original
traversal budget, and may refine each element reader at the same time. -/
theorem readList_transfer {A : Type} {heap : Array Cell} {old new : Nat → Option A}
    {fuel root : Nat} {values : List A} (completed : readList heap old fuel root = some values)
    (preserved : ∀ a x, old a = some x → new a = some x) :
    readList heap new heap.size root = some values := by
  obtain ⟨addresses,walk⟩ := spine_of_read completed
  have subset : addresses.toFinset ⊆ Finset.range heap.size := by
    intro a listed
    exact Finset.mem_range.mpr (spine_addresses walk a (List.mem_toFinset.mp listed))
  have fits := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (spine_nodup walk),Finset.card_range] at fits
  exact spine_replay walk preserved heap.size fits

theorem readList_saturated {A : Type} (heap : Array Cell) (read : Nat → Option A) (fuel root : Nat)
    (wide : heap.size ≤ fuel) : readList heap read heap.size root = readList heap read fuel root := by
  cases result : readList heap read fuel root with
  | some reached => exact readList_transfer result (fun _ _ => id)
  | none =>
    cases small : readList heap read heap.size root with
    | none => rfl
    | some reached =>
      have extended := readList_success_mono (fun _ _ => id) wide small
      rw [result] at extended
      contradiction

end DirectedFlowCutGap.HeapSizedListRead
