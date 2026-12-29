import KeyInner
namespace GraphRegularity.Gate.Blocks
open Key
inductive State where
  | begin (s : Copy.State (Option Bool))
  | next (l r d : Rows)
  | take (r d : Rows) (s : Write.State)
  | copy (l x d : Rows) (s : Copy.State (Option Bool))
  | emit (l r : Rows) (s : Inner.State)
  | done (r d : Rows)
def step : State → Option State
  | .begin s =>
    match Copy.step s with
    | some u => some (.begin u)
    | none => match s with
      | .done l r => some (.next l r [])
      | _ => none
  | .next [] r d => some (.done r d)
  | .next l r d => some (.take r d (.take l [] []))
  | .take r d s =>
    match Write.step false s with
    | some u => some (.take r d u)
    | none => match s with
      | .done l x => some (.copy l x d (.flip r [] []))
      | _ => none
  | .copy l x d s =>
    match Copy.step s with
    | some u => some (.copy l x d u)
    | none => match s with
      | .done r y => some (.emit l r (.next x y d))
      | _ => none
  | .emit l r s =>
    match Inner.step s with
    | some u => some (.emit l r u)
    | none => match s with
      | .done d => some (.next l r d)
      | _ => none
  | _ => none

variable {n : ℕ}
def per (n k : ℕ) := Write.time n + (Copy.time (k*(n+1)) + (Inner.time n k+1+1)+1)+1
theorem len (l : List Tape) (h : ∀ x ∈ l, x.length = n) : (rows l).length = l.length*(n+1) := by
  induction l with
  | nil => simp [rows]
  | cons x l ih =>
    rw [rows,List.flatMap_cons,List.length_append,← rows,ih (by simp_all),
      List.length_cons,Nat.succ_mul, Nat.add_comm]
    simp [row,h x (by simp)]
theorem once (x : Tape) (l d : Rows) (ys : List Tape) (hx : x.length = n)
    (hy : ∀ y ∈ ys, y.length = n) :
    Trace step (per n ys.length) (.next (row x ++ l) (rows ys) d)
      (.next l (rows ys) (both ys.reverse x ++ d)) := by
  have p := (Write.candidate false x l []).lift (g := step) (.take (rows ys) d)
    (by intro i j e; simp only [step,e])
  have q := (Copy.clone (rows ys)).lift (g := step) (.copy l (row x) d)
    (by intro i j e; simp only [step,e])
  have u := (Inner.emit x ys d (by rw [hx]; exact hy)).lift (g := step) (.emit l (rows ys))
    (by intro i j e; simp only [step,e])
  simp only [hx,Bool.false_eq_true,↓reduceIte,List.append_nil] at p u
  rw [len ys hy] at q
  exact .cons (by cases x <;> rfl) (p.trans (.cons rfl (q.trans (.cons rfl (u.trans (.cons rfl (.refl _)))))))
end GraphRegularity.Gate.Blocks
