import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Greedy first-fit grouping with a recorded fee for each reached comparison. -/
namespace DirectedFlowCutGap.MeasuredCompatiblePlacement

def testAll {α : Type} (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true,1)
  | a::as =>
    let checked := test a
    if checked.1 then
      let rest := testAll test as
      (rest.1, checked.2+rest.2+2)
    else (false, checked.2+2)

theorem testAll_value {α : Type} (test : α → Bool × Nat) (xs : List α) :
    (testAll test xs).1 = xs.all (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases checked : (test a).1 <;> simp [testAll, checked, ih]

theorem testAll_paid {α : Type} (test : α → Bool × Nat) (fee : Nat)
    (bound : ∀ a, (test a).2 ≤ fee) (xs : List α) :
    (testAll test xs).2 ≤ xs.length*(fee+2)+1 := by
  induction xs with
  | nil => simp [testAll]
  | cons a as ih =>
    have head := bound a
    cases checked : (test a).1 <;> simp only [testAll, checked, Bool.false_eq_true,
      ite_false, ite_true, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def placeReference {α : Type} (test : α → α → Bool) (s : α) :
    List (List α) → List (List α)
  | [] => [[s]]
  | g::gs => if g.all (test s) then (s::g)::gs else g::placeReference test s gs

def reference {α : Type} (test : α → α → Bool) : List α → List (List α)
  | [] => []
  | s::ss => placeReference test s (reference test ss)

private def place {α : Type} (test : α → α → Bool × Nat) (s : α) :
    List (List α) → List (List α) × Nat
  | [] => ([[s]],3)
  | g::gs =>
    let checked := testAll (test s) g
    if checked.1 then ((s::g)::gs, checked.2+2)
    else
      let rest := place test s gs
      (g::rest.1, checked.2+rest.2+2)

private theorem place_value {α : Type} (test : α → α → Bool × Nat) (s : α)
    (groups : List (List α)) :
    (place test s groups).1 = placeReference (fun u v => (test u v).1) s groups := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [place, placeReference, ← testAll_value (test s) g]
    split <;> simp_all

private def size {α : Type} : List (List α) → Nat
  | [] => 0
  | g::gs => g.length + 1 + size gs

private theorem size_bounds {α : Type} (gs : List (List α)) :
    gs.length ≤ size gs ∧ ∀ g ∈ gs, g.length ≤ size gs := by
  induction gs with
  | nil => simp [size]
  | cons g gs ih =>
    simp only [List.length_cons, size]
    refine ⟨by omega, fun k member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have within := ih.2 k later
      omega

private theorem place_size {α : Type} (test : α → α → Bool × Nat) (s : α) (gs : List (List α)) :
    size (place test s gs).1 ≤ size gs + 2 := by
  induction gs with
  | nil => simp [place, size]
  | cons g gs ih =>
    cases checked : (testAll (test s) g).1 <;>
      simp only [place, checked, Bool.false_eq_true, ite_false, ite_true, size, List.length_cons] <;> omega

private theorem place_bounds {α : Type} (test : α → α → Bool × Nat) (s : α) (fee : Nat)
    (bound : ∀ u v, (test u v).2 ≤ fee) (gs : List (List α)) :
    (place test s gs).2 ≤ size gs*(fee+4)+3 := by
  induction gs with
  | nil => simp [size, place]
  | cons g gs ih =>
    have visited := testAll_paid (test s) fee (bound s) g
    have width := Nat.mul_le_mul_left g.length (show fee+2 ≤ fee+4 by omega)
    cases checked : (testAll (test s) g).1 <;>
      simp only [place, checked, Bool.false_eq_true, ite_false, ite_true,
        size, Nat.add_mul, Nat.one_mul] <;> omega

def group {α : Type} (test : α → α → Bool × Nat) : List α → List (List α) × Nat
  | [] => ([],1)
  | s::ss =>
    let earlier := group test ss
    let added := place test s earlier.1
    (added.1, earlier.2+added.2+2)

theorem group_value {α : Type} (test : α → α → Bool × Nat) (rows : List α) :
    (group test rows).1 = reference (fun u v => (test u v).1) rows := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [group, reference, place_value, ih]

def budget (count fee : Nat) : Nat :=
  count*(count+1)*(fee+4)+(count+1)*5

private theorem group_size {α : Type} (test : α → α → Bool × Nat) (rows : List α) :
    size (group test rows).1 ≤ 2*rows.length := by
  induction rows with
  | nil => simp [group, size]
  | cons s ss ih =>
    exact (place_size test s (group test ss).1).trans (by simp only [List.length_cons]; omega)

theorem group_paid {α : Type} (test : α → α → Bool × Nat)
    (fee : Nat) (bound : ∀ u v, (test u v).2 ≤ fee) (rows : List α) :
    (group test rows).2 ≤ budget rows.length fee := by
  induction rows with
  | nil => simp [group, budget]
  | cons s ss ih =>
    have work := ((place_bounds test s fee bound (group test ss).1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (fee+4) (group_size test ss)) 3))
    simp only [group, List.length_cons]
    calc
      _ ≤ budget ss.length fee + (2*ss.length*(fee+4)+3)+2 :=
        Nat.add_le_add_right (Nat.add_le_add ih work) 2
      _ ≤ budget (ss.length+1) fee := by
        unfold budget
        have expand :
            (ss.length+1)*(ss.length+1+1)*(fee+4) =
              ss.length*(ss.length+1)*(fee+4) + 2*ss.length*(fee+4)+2*(fee+4) := by ring
        rw [expand]
        omega

theorem group_shape {α : Type} (test : α → α → Bool × Nat) (rows : List α) :
    (group test rows).1.length ≤ 2*rows.length ∧
      ∀ g ∈ (group test rows).1, g.length ≤ 2*rows.length := by
  let gs := (group test rows).1
  have total := group_size test rows
  exact ⟨(size_bounds gs).1.trans total, fun g member => ((size_bounds gs).2 g member).trans total⟩

end DirectedFlowCutGap.MeasuredCompatiblePlacement
