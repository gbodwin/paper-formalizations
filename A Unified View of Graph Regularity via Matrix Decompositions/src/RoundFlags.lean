import RoundTrace
namespace GraphRegularity.Gate
abbrev Rows := List (Option Bool)
def row (l : Tape) : Rows := l.map some ++ [none]
def halves (m : Bool) (n k : ℕ) := if m then decide (k = n/2) else true
namespace ReadRow
inductive State where
  | take (src dest : Rows) (a b : Tape) (p q : ℕ)
  | count (src dest : Rows) (a b : Tape) (p q : ℕ)
  | bad (src dest : Rows) (a b : Tape) (p q : ℕ)
  | test (src dest : Rows) (a b : Tape) (q : ℕ)
  | done (src dest : Rows) (a b : Tape) (ok : Bool)
deriving Repr

def step : State → Option State
  | .take (some x::s) t a b p q => some (.take s (some x::t) (x::a) (x::b)
      (if x then p+1 else p) (if x then q else q+1))
  | .take (none::s) t a b p q => some (.count s t a b p q)
  | .count s t a b (p+1) (q+1) => some (.count s t a b p q)
  | .count s t a b 0 0 => some (.done s t a b true)
  | .count s t a b 0 (q+1) => some (.test s t a b q)
  | .count s t a b (p+1) 0 => some (.bad s t a b p 0)
  | .test s t a b 0 => some (.done s t a b true)
  | .test s t a b (q+1) => some (.bad s t a b 0 q)
  | .bad s t a b (p+1) q => some (.bad s t a b p q)
  | .bad s t a b 0 (q+1) => some (.bad s t a b 0 q)
  | .bad s t a b 0 0 => some (.done s t a b false)
  | _ => none

variable (s t : Rows) (a b : Tape) (p q : ℕ)
theorem badT : Trace step (p+q+1) (.bad s t a b p q) (.done s t a b false) := by
  induction p with
  | zero =>
    rw [zero_add]
    induction q with
    | zero => exact .cons rfl (.refl _)
    | succ q ih => exact .cons rfl ih
  | succ p ih => rw [Nat.succ_add]; exact .cons rfl ih

theorem countT : Within step (p+q+1) (.count s t a b p q)
    (.done s t a b (decide (p = (p+q)/2))) := by
  induction p generalizing q with
  | zero =>
    rw [zero_add]
    match q with
    | 0 => exact .one rfl
    | 1 => exact .cons rfl (.one rfl)
    | k+2 =>
      rw [show decide (0 = (k+2)/2) = false from decide_eq_false (by omega)]
      have h := badT s t a b 0 k
      rw [zero_add] at h
      exact .cons rfl (.cons rfl (.exactT h))
  | succ p ih =>
    cases q with
    | zero =>
      rw [show decide (p+1 = (p+1+0)/2) = false from decide_eq_false (by omega)]
      exact .cons rfl (.exactT (badT s t a b p 0))
    | succ q =>
      rw [show decide (p+1 = (p+1+(q+1))/2) = decide (p=(p+q)/2) by
        apply decide_eq_decide.mpr; omega]
      refine (Within.cons (f := step) (x := .count s t a b (p+1) (q+1))
        (y := .count s t a b p q) rfl (ih q)).mono ?_
      omega

theorem takeT (l : Tape) : Trace step (l.length+1)
    (.take (row l ++ s) t a b p q)
    (.count s ((l.reverse.map some) ++ t) (l.reverse ++ a) (l.reverse ++ b)
      (p+l.count true) (q+l.count false)) := by
  induction l generalizing t a b p q with
  | nil => exact .cons rfl (.refl _)
  | cons x l ih =>
    simp [row] at ih
    cases x <;> simp only [row,List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.length_cons,List.count_cons]
    all_goals
      simp
      first
      | rw [← add_assoc q,add_right_comm q]; exact .cons rfl (ih _ _ _ _ _)
      | rw [← add_assoc p,add_right_comm p]; exact .cons rfl (ih _ _ _ _ _)

theorem counts (l : Tape) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp <;> omega

def start (src dest : Rows) := State.take src (none::dest) [] [] 0 0

theorem read (l : Tape) : Within step (2*l.length+2)
    (start (row l.reverse ++ s) t)
    (.done s (row l ++ t) l l (decide (l.count true = l.length/2))) := by
  have a := takeT s (none::t) [] [] 0 0 l.reverse
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,zero_add,List.count_reverse] at a
  have b := countT s (l.map some ++ none::t) l l (l.count true) (l.count false)
  rw [counts] at b
  rw [show row l ++ t = l.map some ++ none::t by simp [row]]
  exact ((Within.exactT a).trans b).mono (by omega)
end ReadRow
end GraphRegularity.Gate
