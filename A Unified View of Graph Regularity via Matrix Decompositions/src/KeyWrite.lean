import KeySeen
namespace GraphRegularity.Gate.Key.Write
inductive State where
  | copy (x : Tape) (t a : Rows)
  | take (u t a : Rows)
  | back (u t a : Rows)
  | done (u t : Rows)
deriving Repr
def step (skip : Bool) : State → Option State
  | .copy (v::x) t a => some (.copy x t (some v::a))
  | .copy [] t a => some (.back [] (if skip then t else none::t) a)
  | .take (some v::u) t a => some (.take u t (some v::a))
  | .take (none::u) t a => some (.back u (if skip then t else none::t) a)
  | .back u t (v::a) => some (.back u (if skip then t else v::t) a)
  | .back u t [] => some (.done u t)
  | _ => none

variable (b : Bool) (x : Tape) (u t a : Rows)
theorem copyT :
    Trace (step b) (x.length+1) (.copy x t a)
      (.back [] (if b then t else none::t) ((x.map some).reverse ++ a)) := by
  induction x generalizing a with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem takeT :
    Trace (step b) (x.length+1) (.take (row x ++ u) t a)
      (.back u (if b then t else none::t) ((x.map some).reverse ++ a)) := by
  induction x generalizing a with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih =>
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem backT :
    Trace (step b) (a.length+1) (.back u t a)
      (.done u (if b then t else a.reverse ++ t)) := by
  induction a generalizing t with
  | nil => cases b <;> exact .cons rfl (.refl _)
  | cons v a ih =>
    cases b <;> simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> exact .cons rfl (ih _)
def time (l : ℕ) := l+1+(l+1)
theorem finish :
    Trace (step b) (x.length+1)
      (.back u (if b then t else none::t) (x.map some).reverse)
      (.done u (if b then t else row x ++ t)) := by
  have z := backT b u (if b then t else none::t) (x.map some).reverse
  cases b <;> simpa [row] using z
theorem key :
    Trace (step b) (time x.length) (.copy x t []) (.done [] (if b then t else row x ++ t)) := by
  have h := copyT b x t []
  rw [List.append_nil] at h
  exact h.trans (finish _ _ _ _)
theorem candidate :
    Trace (step b) (time x.length) (.take (row x ++ u) t [])
      (.done u (if b then t else row x ++ t)) := by
  have h := takeT b x u t []
  rw [List.append_nil] at h
  exact h.trans (finish _ _ _ _)
end GraphRegularity.Gate.Key.Write
