import Moves
namespace Steal.Hex
abbrev Cell (n : Nat) := Fin n × Fin n
abbrev Board (n : Nat) := Cell n → Option Bool
variable {n : Nat}
def cells (n : Nat) : List (Cell n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x,y)
theorem allCells (n : Nat) : Covers (cells n) := by
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange x,
    List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩⟩
theorem lenCells (n : Nat) : (cells n).length = n*n := by
  unfold cells
  generalize h : List.finRange n = L
  have a : L.length = n := by rw [← h,List.length_finRange]
  suffices ∀ K : List (Fin n),
      (K.flatMap fun x => L.map fun y => (x,y)).length = K.length*n by rw [this,a]
  intro K
  induction K with
  | nil => simp
  | cons x K ih => simp [ih,a,Nat.add_mul,Nat.add_comm]

abbrev Blank (Q : Board n) := {x // Q x = none}
def blanks (Q : Board n) : List (Blank Q) :=
  (cells n).filterMap fun x => if h : Q x = none then some ⟨x,h⟩ else none
theorem allBlanks (Q : Board n) : Covers (blanks Q) := by
  rintro ⟨x,h⟩
  exact List.mem_filterMap.mpr ⟨x,allCells n x,by simp [h]⟩
theorem lenBlanks (Q : Board n) : (blanks Q).length ≤ n*n :=
  (lenCells n) ▸ List.length_filterMap_le _ _

-- Row increases downwards, column increases to the right. Forward diagonal is down-left.
def edge (x y : Cell n) : Bool :=
  let a := x.1.val
  let b := x.2.val
  let c := y.1.val
  let d := y.2.val
  ((a == c) && ((b+1 == d) || (d+1 == b))) ||
  ((a+1 == c) && ((b == d) || (d+1 == b))) ||
  ((c+1 == a) && ((b == d) || (b+1 == d)))
def coord (red : Bool) (x : Cell n) := if red then x.1.val else x.2.val
def start (red : Bool) (x : Cell n) := coord red x == 0
def finish (red : Bool) (x : Cell n) := coord red x + 1 == n

inductive Reach (red : Bool) (S : Hand (Cell n)) : Cell n → Prop
| first {x : Cell n} : start red x = true → S x → Reach red S x
| step {x y : Cell n} : Reach red S x → edge x y = true → S y → Reach red S y

def Cross (red : Bool) (S : Hand (Cell n)) :=
  ∃ x, finish red x = true ∧ Reach red S x

theorem crossUp (red : Bool) : Up (Cross (n := n) red) := by
  rintro S T sub ⟨x,f,h⟩
  refine ⟨x,f,?_⟩
  clear f
  induction h with
  | first a b => exact .first a (sub _ b)
  | step _ e b ih => exact .step ih e (sub _ b)

def marks (Q : Board n) (red : Bool) (S : Hand (Blank Q)) : Hand (Cell n) :=
  fun x => if h : Q x = none then S ⟨x,h⟩ else Q x = some red
def win (Q : Board n) (red : Bool) : Goal (Blank Q) := fun S => Cross red (marks Q red S)
theorem winUp (Q : Board n) (red : Bool) : Up (win Q red) := by
  intro S T h
  apply crossUp
  intro x
  unfold marks
  split
  · exact h _
  · exact id

def HexTheorem := ∀ n, 0 < n → Dual (Cross (n := n) true) (Cross false)
theorem winDual (external : HexTheorem) (Q : Board n) (pos : 0 < n) :
    Dual (win Q true) (win Q false) := by
  intro A
  have e : (fun i => ¬ marks Q true A i) = marks Q false (fun i => ¬ A i) := by
    funext i
    unfold marks
    split
    · rfl
    · cases h : Q i with
      | none => contradiction
      | some z => cases z <;> simp
  unfold win
  rw [external n pos _,e]

def decision (Q : Board n) := Force (win Q true) (win Q false) true nil nil

-- Parallel flood fill from the relevant side. One round per cell suffices.
def next (red : Bool) (S T : Hand (Cell n)) : Hand (Cell n) :=
  fun y => T y ∨ (S y ∧ (start red y = true ∨ ∃ x, T x ∧ edge x y = true))
def flood (red : Bool) (S : Hand (Cell n)) : Nat → Hand (Cell n)
| 0 => nil
| t+1 => next red S (flood red S t)

theorem sound (red : Bool) (S : Hand (Cell n)) (t : Nat) :
    Sub (flood red S t) (Reach red S) := by
  induction t with
  | zero => exact fun _ h => False.elim h
  | succ _ ih =>
    rintro y (a|⟨s,b|⟨x,h,e⟩⟩)
    · exact ih _ a
    · exact .first b s
    · exact .step (ih _ h) e s

theorem stable {X : Type} (xs : List X) (c : Covers xs) (F : Hand X → Hand X)
    (grow : ∀ A, Sub A (F A)) (s : Nat → Hand X) (step : ∀ t, s (t+1) = F (s t)) :
    s xs.length = F (s xs.length) := by
  classical
  let count := fun t => (xs.filter fun i => decide (s t i)).length
  have strict : ∀ t, s t ≠ F (s t) → count t < count (t+1) := by
    intro t ne
    let a := fun i => decide (s t i)
    let b := fun i => decide (s (t+1) i)
    have inc : ∀ i, s t i → s (t+1) i := by rw [step]; exact grow _
    have eq : (xs.filter b).filter a = xs.filter a := by
      rw [List.filter_filter]
      congr 1
      funext i
      by_cases h : s t i
      · simp [a,b,h,inc i h]
      · simp [a,h]
    have small : (xs.filter a).Sublist (xs.filter b) := eq ▸ List.filter_sublist
    apply Nat.lt_of_le_of_ne small.length_le
    intro same
    have eql := small.eq_of_length same
    apply ne
    rw [← step]
    funext i
    have iffMem := congrArg (fun L => i ∈ L) eql
    simpa [a,b,c i] using iffMem
  have bound : ∀ t, s t ≠ F (s t) → t < count (t+1) := by
    intro t
    induction t with
    | zero => intro h; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (strict _ h)
    | succ t ih =>
      intro h
      apply Nat.lt_of_le_of_lt _ (strict _ h)
      apply ih
      intro e
      apply h
      rw [step,← e,e]
      exact congrArg F e
  apply Classical.byContradiction
  intro h
  exact Nat.not_lt_of_le (List.length_filter_le _ _) (bound _ h)

theorem complete (red : Bool) (S : Hand (Cell n)) :
    flood red S (n*n) = Reach red S := by
  have eq := stable (cells n) (allCells n) (next red S) (fun _ _ a => .inl a)
      (flood red S) (fun _ => rfl)
  rw [lenCells] at eq
  funext i
  apply propext
  refine ⟨sound red S _ i, ?_⟩
  intro h
  induction h with
  | first a b => rw [eq]; exact .inr ⟨b,.inl a⟩
  | step _ e b ih => rw [eq]; exact .inr ⟨b,.inr ⟨_,ih,e⟩⟩
end Steal.Hex
