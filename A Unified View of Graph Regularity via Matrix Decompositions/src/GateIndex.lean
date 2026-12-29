import GateTrace
namespace GraphRegularity.Gate
abbrev Symbol := Sum Bool (Bool × Bool)
abbrev Store := List Symbol
structure Word where
  neg : Bool
  num : Tape
  den : Tape
deriving Repr

def word (w : ℕ) (x : ℚ) : Word :=
  ⟨decide (x.num < 0),(bits w x.num.natAbs).reverse,(bits w x.den).reverse⟩
def digits : ℕ → ℕ → ℕ → Store
  | 0,_,_ => []
  | w+1,x,y => .inr (decide (x%2=1),decide (y%2=1))::digits w (x/2) (y/2)
def record (w : ℕ) (x : ℚ) : Store :=
  digits w x.num.natAbs x.den ++ [.inl (decide (x.num < 0))]
def table (w : ℕ) (xs : List ℚ) : Store := xs.flatMap (record w)
@[simp] theorem digits_length (w x y : ℕ) : (digits w x y).length = w := by
  induction w generalizing x y <;> simp [digits, *]
@[simp] theorem table_length (w : ℕ) (l : List ℚ) : (table w l).length = l.length*(w+1) := by
  induction l with
  | nil => simp [table]
  | cons x l ih =>
    rw [table,List.flatMap_cons, List.length_append,← table,ih]
    simp [record,add_mul,add_comm]

/-- The index is a unary stack, consumed a unit at each skipped sign marker. -/
inductive Fetch where
  | seek (k : ℕ) (u r : Store) (a b : Tape)
  | restore (u r : Store) (x : Word)
  | out (u : Store) (x : Word)
deriving Repr

def fetch : Fetch → Option Fetch
  | .seek 0 (.inr (i,j)::u) r a b =>
      some (.seek 0 u (.inr (i,j)::r) (i::a) (j::b))
  | .seek 0 (.inl s::u) r a b => some (.restore u (.inl s::r) ⟨s,a,b⟩)
  | .seek (k+1) (.inr v::u) r a b => some (.seek (k+1) u (.inr v::r) a b)
  | .seek (k+1) (.inl s::u) r a b => some (.seek k u (.inl s::r) a b)
  | .restore u (v::r) x => some (.restore (v::u) r x)
  | .restore u [] x => some (.out u x)
  | _ => none

theorem skipDigits (k w x y : ℕ) (u r : Store) :
    Trace fetch w (.seek (k+1) (digits w x y ++ u) r [] [])
      (.seek (k+1) u ((digits w x y).reverse ++ r) [] []) := by
  induction w generalizing x y r with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)

theorem readDigits (w x y : ℕ) (u r : Store) (a b : Tape) :
    Trace fetch w (.seek 0 (digits w x y ++ u) r a b)
      (.seek 0 u ((digits w x y).reverse ++ r)
        ((bits w x).reverse ++ a) ((bits w y).reverse ++ b)) := by
  induction w generalizing x y r a b with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,bits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _ _ _)

theorem restoreTrace (u r : Store) (x : Word) :
    Trace fetch (r.length+1) (.restore u r x) (.out (r.reverse ++ u) x) := by
  induction r generalizing u with
  | nil => exact .cons rfl (.refl _)
  | cons v r ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
end GraphRegularity.Gate
