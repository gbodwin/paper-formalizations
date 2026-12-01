import DirectedFlowCutGap.RelocatedReadList

/-! Meter the actual array traversal, with the same result and short-circuits.
The charge counts a cell lookup and a list allocation independently. -/
namespace DirectedFlowCutGap.RelocatedListWork

open DispatchCore RelocatedReadList

def readCounted {A : Type} (heap : Array Cell) (read : Nat → Option A × Nat) :
    Nat → Nat → Option (List A) × Nat
  | 0,_ => (none,1)
  | fuel+1,root =>
    match heap[root]? with
    | some .nil => (some [],1)
    | some (.pair head tail) =>
      let item := read head
      match item.1 with
      | none => (none,item.2+1)
      | some value =>
        let rest := readCounted heap read fuel tail
        (rest.1.map (List.cons value),item.2+rest.2+2)
    | _ => (none,1)

theorem readCounted_value {A : Type} (heap : Array Cell) (read : Nat → Option A × Nat)
    (fuel root : Nat) :
    (readCounted heap read fuel root).1 = readList heap (fun i => (read i).1) fuel root := by
  induction fuel generalizing root with
  | zero => rfl
  | succ fuel ih =>
    cases seen : heap[root]? with
    | none => simp only [readCounted, readList, seen]
    | some cell =>
      cases cell with
      | nil | flag => simp only [readCounted, readList, seen]
      | pair head tail =>
        cases item : (read head).1 with
        | none => simp only [readCounted, readList, seen, item]
        | some value => simp only [readCounted, readList, seen, item, ih]

theorem readCounted_work {A : Type} (heap : Array Cell) (read : Nat → Option A × Nat)
    {limit : Nat} (paid : ∀ address, (read address).2 ≤ limit) (fuel root : Nat) :
    (readCounted heap read fuel root).2 ≤ fuel*(limit+2)+1 := by
  induction fuel generalizing root with
  | zero => simp only [readCounted, Nat.zero_mul, Nat.zero_add, Nat.le_refl]
  | succ fuel ih =>
    have trivialBound : 1 ≤ (fuel+1)*(limit+2)+1 := Nat.le_add_left 1 _
    cases seen : heap[root]? with
    | none => simpa only [readCounted, seen] using trivialBound
    | some cell =>
      cases cell with
      | nil | flag => simpa only [readCounted, seen] using trivialBound
      | pair head tail =>
        have headWork := paid head
        have tailWork := ih tail
        cases item : (read head).1 with
        | none =>
          simp only [readCounted, seen, item, Nat.succ_mul]
          omega
        | some value =>
          simp only [readCounted, seen, item, Nat.succ_mul]
          omega

theorem readList_length {A : Type} {heap : Array Cell} {read : Nat → Option A}
    {fuel root : Nat} {items : List A} (found : readList heap read fuel root = some items) :
    items.length ≤ fuel := by
  induction fuel generalizing root items with
  | zero => contradiction
  | succ fuel ih =>
    cases seen : heap[root]? with
    | none => simp only [readList, seen, reduceCtorEq] at found
    | some cell =>
      cases cell with
      | nil =>
        simp only [readList, seen, Option.some.injEq] at found
        subst items
        exact Nat.zero_le _
      | flag => simp only [readList, seen, reduceCtorEq] at found
      | pair head tail =>
        cases item : read head with
        | none => simp only [readList, seen, item, reduceCtorEq] at found
        | some value =>
          cases later : readList heap read fuel tail with
          | none => simp only [readList, seen, item, later, Option.map_none, reduceCtorEq] at found
          | some rest =>
            simp only [readList, seen, item, later, Option.map_some, Option.some.injEq] at found
            subst items
            exact Nat.succ_le_succ (ih later)

theorem readList_forall {A : Type} {heap : Array Cell} {read : Nat → Option A} {p : A → Prop}
    (valid : ∀ addr item, read addr = some item → p item)
    {fuel root : Nat} {items : List A} (found : readList heap read fuel root = some items) :
    ∀ item ∈ items, p item := by
  induction fuel generalizing root items with
  | zero => contradiction
  | succ fuel ih =>
    cases seen : heap[root]? with
    | none => simp only [readList, seen, reduceCtorEq] at found
    | some cell =>
      cases cell with
      | nil =>
        simp only [readList, seen, Option.some.injEq] at found
        subst items
        exact fun _ member => (List.not_mem_nil member).elim
      | flag => simp only [readList, seen, reduceCtorEq] at found
      | pair head tail =>
        cases item : read head with
        | none => simp only [readList, seen, item, reduceCtorEq] at found
        | some value =>
          cases later : readList heap read fuel tail with
          | none => simp only [readList, seen, item, later, Option.map_none, reduceCtorEq] at found
          | some rest =>
            simp only [readList, seen, item, later, Option.map_some, Option.some.injEq] at found
            subst items
            intro observed member
            rcases List.mem_cons.mp member with equal | remaining
            · subst observed
              exact valid head value item
            · exact ih later observed remaining

def word (heap : Array Cell) (fuel root : Nat) : Option (List Bool) × Nat :=
  readCounted heap (fun address => (readFlag heap address,1)) fuel root

theorem word_value (heap : Array Cell) (fuel root : Nat) : (word heap fuel root).1 = readWord heap fuel root :=
  readCounted_value heap (fun address => (readFlag heap address,1)) fuel root

theorem word_work (heap : Array Cell) (fuel root : Nat) : (word heap fuel root).2 ≤ 3*fuel+1 := by
  have bounded := readCounted_work heap (fun address => (readFlag heap address,1))
    (limit := 1) (fun _ => Nat.le_refl 1) fuel root
  change (word heap fuel root).2 ≤ fuel*3+1 at bounded
  rw [Nat.mul_comm fuel] at bounded
  exact bounded

theorem word_length {heap : Array Cell} {fuel root : Nat} {bits : List Bool}
    (found : (word heap fuel root).1 = some bits) : bits.length ≤ fuel := by
  rw [word_value] at found
  exact readList_length found

end DirectedFlowCutGap.RelocatedListWork
