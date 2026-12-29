import KeyOrder
namespace GraphRegularity.Gate.Blocks.Inner
open Key
inductive State where
  | next (x r d : Rows)
  | take (x : Rows) (s : Write.State)
  | copy (r : Rows) (s : Copy.State (Option Bool))
  | done (d : Rows)
def step : State → Option State
  | .next [] [] d => some (.done d)
  | .next (_::x) [] d => some (.next x [] d)
  | .next x r d => some (.take x (.take r d []))
  | .take x s =>
    match Write.step false s with
    | some u => some (.take x u)
    | none => match s with
      | .done r d => some (.copy r (.flip x [] d))
      | _ => none
  | .copy r s =>
    match Copy.step s with
    | some u => some (.copy r u)
    | none => match s with
      | .done x d => some (.next x r d)
      | _ => none
  | _ => none
theorem clearT (x d : Rows) :
    Trace step (x.length+1) (.next x [] d) (.done d) := by
  induction x with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
def per (n : ℕ) := Write.time n + (Copy.time (n+1)+1+1)+1
theorem put (x y : Tape) (r d : Rows) (h : x.length = y.length) :
    Trace step (per x.length) (.next (row x) (row y ++ r) d)
      (.next (row x) r (row x ++ row y ++ d)) := by
  have p := (Write.candidate false y r d).lift (g := step) (.take (row x))
    (by intro i j e; simp only [step,e])
  have q := (Copy.both (row x) (row y ++ d)).lift (g := step) (.copy r)
    (by intro i j e; simp only [step,e])
  rw [← h] at p
  rw [show (row x).length = x.length+1 by simp [row]] at q
  rw [List.append_assoc]
  exact .cons (by cases y <;> cases x <;> rfl) (p.trans (.cons rfl (q.trans (.cons rfl (.refl _)))))
def time (n k : ℕ) := k*per n+(n+1+1)
theorem emit (x : Tape) (ys : List Tape) (d : Rows) (h : ∀ y ∈ ys, y.length = x.length) :
    Trace step (time x.length ys.length) (.next (row x) (rows ys) d)
      (.done (both ys.reverse x ++ d)) := by
  induction ys generalizing d with
  | nil =>
    have q := clearT (row x) d
    rw [show (row x).length = x.length+1 by simp [row]] at q
    rw [time,List.length_nil,zero_mul,zero_add]
    exact q
  | cons y ys ih =>
    have u := ih (row x ++ row y ++ d) (by intro t ht; exact h t (by simp [ht]))
    rw [List.reverse_cons,both,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.length_cons,time,Nat.succ_mul,
      Nat.add_comm (ys.length * _),Nat.add_assoc]
    exact (put x y (rows ys) d (h _ (by simp)).symm).trans u
end GraphRegularity.Gate.Blocks.Inner
