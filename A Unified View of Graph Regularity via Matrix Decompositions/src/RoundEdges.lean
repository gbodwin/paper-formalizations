import RoundTrace
namespace GraphRegularity.Gate.Edges
inductive State where
  | outer (xs ys graph spent : Tape) (s : ℕ)
  | inner (x : Bool) (xs ys buf graph spent : Tape) (s : ℕ)
  | back (xs ys buf graph spent : Tape) (s : ℕ)
  | clean (ys spent : Tape) (s : ℕ)
  | restore (spent graph : Tape) (s w : ℕ)
  | done (graph : Tape) (s w : ℕ)
deriving Repr

def hit (x y z : Bool) := x && !y && z
def step : State → Option State
  | .outer (x::xs) ys g r s => some (.inner x xs ys [] g r s)
  | .inner x xs (y::ys) u (z::g) r s =>
      some (.inner x xs ys (y::u) g (z::r) (if hit x y z then s+1 else s))
  | .inner _ xs [] u g r s => some (.back xs [] u g r s)
  | .back xs ys (y::u) g r s => some (.back xs (y::ys) u g r s)
  | .back xs ys [] g r s => some (.outer xs ys g r s)
  | .outer [] ys [] r s => some (.clean ys r s)
  | .clean (_::ys) r s => some (.clean ys r s)
  | .clean [] r s => some (.restore r [] s 1)
  | .restore (z::r) g s w => some (.restore r (z::g) s (w+1))
  | .restore [] g s w => some (.done g s w)
  | _ => none

theorem backT (xs ys u g r : Tape) (s : ℕ) :
    Trace step (u.length+1) (.back xs ys u g r s) (.outer xs (u.reverse ++ ys) g r s) := by
  induction u generalizing ys with
  | nil => exact .cons rfl (.refl _)
  | cons y u ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem cleanT (ys r : Tape) (s : ℕ) :
    Trace step (ys.length+1) (.clean ys r s) (.restore r [] s 1) := by
  induction ys with
  | nil => exact .cons rfl (.refl _)
  | cons y ys ih => exact .cons rfl ih

theorem restoreT (r g : Tape) (s w : ℕ) :
    Trace step (r.length+1) (.restore r g s w) (.done (r.reverse ++ g) s (w+r.length)) := by
  induction r generalizing g w with
  | nil => exact .cons rfl (.refl _)
  | cons z r ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [← add_assoc,add_right_comm w]
    exact .cons rfl (ih _ _)

variable {V : Type} (f : V → Bool) (A : V → V → Bool)
def cells (v : V) (l : List V) := l.map (A v)
def tally (v : V) (l : List V) := (l.map fun i => (hit (f v) (f i) (A v i)).toNat).sum
def matrix (u l : List V) := u.flatMap fun v => cells A v l
def total (u l : List V) := (u.map fun v => tally f A v l).sum

theorem innerT (v : V) (l : List V) (xs u g r : Tape) (s : ℕ) :
    Trace step (l.length+1)
      (.inner (f v) xs (l.map f) u (cells A v l ++ g) r s)
      (.back xs [] ((l.map f).reverse ++ u) g ((cells A v l).reverse ++ r) (s+tally f A v l)) := by
  induction l generalizing u r s with
  | nil => exact .cons rfl (.refl _)
  | cons i l ih =>
    simp only [cells,tally,List.map_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.length_cons,List.sum_cons]
    rw [← add_assoc s,show s+(hit (f v) (f i) (A v i)).toNat =
      (if hit (f v) (f i) (A v i) then s+1 else s) by cases hit (f v) (f i) (A v i) <;> rfl]
    exact .cons rfl (ih _ _ _)
end GraphRegularity.Gate.Edges
