import AddrMerge
namespace GraphRegularity.Gate.Join.Leaf
inductive State where
  | make (n j : ℕ) (hit : Bool) (x : Tape) (a : ℕ)
  | write (x : Tape) (a : ℕ) (d : Rows)
  | blank (a : ℕ) (d : Rows)
  | done (d : Rows)
deriving Repr
def step : State → Option State
  | .make (n+1) (j+1) false x a => some (.make n j false (false::x) (a+1))
  | .make (n+1) 0 b x a => some (.make n 0 true ((!b)::x) (a+1))
  | .make 0 0 true x a => some (.write x a [none])
  | .write (v::x) a d => some (.write x a (some v::d))
  | .write [] a d => some (.blank a (none::d))
  | .blank (a+1) d => some (.blank a (some false::d))
  | .blank 0 d => some (.done d)
  | _ => none

variable {V : Type} [DecidableEq V] (v : V)
theorem tail (l : List V) (h : v ∉ l) (x : Tape) (a : ℕ) :
    Trace step (l.length+1) (.make l.length 0 true x a)
      (.write ((mask l {v}).reverse ++ x) (a+l.length) [none]) := by
  induction l generalizing x a with
  | nil => exact .cons rfl (.refl _)
  | cons y l ih =>
    obtain ⟨ne,h⟩ := show v ≠ y ∧ v ∉ l by simpa using h
    rw [List.length_cons,show a+(l.length+1) = a+1+l.length by omega]
    have z : mark {v} y = false := by simp [mark,Ne.symm ne]
    simp only [mask,List.map_cons,List.reverse_cons,z,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih h _ _)
theorem makeT (l r : List V) (hl : v ∉ l) (hr : v ∉ r) (x : Tape) (a : ℕ) :
    let vs := l ++ v::r
    Trace step (vs.length+1) (.make vs.length l.length false x a)
      (.write ((mask vs {v}).reverse ++ x) (a+vs.length) [none]) := by
  induction l generalizing x a with
  | nil =>
    have z : mark {v} v = true := by simp [mark]
    simp only [List.nil_append,List.length_cons,List.length_nil,mask,List.map_cons,
      List.reverse_cons,z,List.append_assoc,List.singleton_append]
    rw [show a+(r.length+1) = a+1+r.length by omega]
    exact .cons rfl (tail v r hr _ _)
  | cons y l ih =>
    obtain ⟨ne,h⟩ := show v ≠ y ∧ v ∉ l by simpa using hl
    have z : mark {v} y = false := by simp [mark,Ne.symm ne]
    simp only [List.cons_append,List.length_cons,mask,List.map_cons,List.reverse_cons,z,
      List.append_assoc,List.nil_append]
    rw [show a+((l ++ v::r).length+1) = a+1+(l ++ v::r).length by omega]
    exact .cons rfl (ih h _ _)
theorem writeT (x : Tape) (a : ℕ) (d : Rows) :
    Trace step (x.length+1) (.write x a d) (.blank a (none::(x.reverse.map some ++ d))) := by
  induction x generalizing d with
  | nil => exact .cons rfl (.refl _)
  | cons y x ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem blankT (l : List V) (d : Rows) :
    Trace step (l.length+1) (.blank l.length d)
      (.done (((mask l ∅).reverse.map some) ++ d)) := by
  induction l generalizing d with
  | nil => exact .cons rfl (.refl _)
  | cons y l ih =>
    have z : mark ∅ y = false := by simp [mark]
    simp only [List.length_cons,mask,List.map_cons,List.reverse_cons,List.map_append,List.append_assoc,z]
    exact .cons rfl (ih _)
theorem leaf (l r : List V) (hl : v ∉ l) (hr : v ∉ r) :
    let vs := l ++ v::r
    (Trace.advance step)^[3*vs.length+3] (.make vs.length l.length false [] 0) =
      .done (Pool.saved vs [∅,{v}]) := by
  intro vs
  have a := makeT v l r hl hr [] 0
  dsimp only at a
  rw [List.append_nil,zero_add] at a
  have b := writeT (mask vs {v}).reverse vs.length [none]
  rw [List.length_reverse,List.reverse_reverse,show (mask vs {v}).length = vs.length by simp [mask]] at b
  have c := blankT vs.reverse (none::((mask vs {v}).map some ++ [none]))
  rw [List.length_reverse,show (mask vs.reverse ∅).reverse = mask vs ∅ by simp [mask]] at c
  have t := ((a.trans b).trans c).run
  rw [show 3*vs.length+3 = vs.length+1+(vs.length+1)+(vs.length+1) by ring]
  simpa only [Pool.saved,List.flatMap_cons,List.flatMap_nil,row,List.append_nil,
    List.append_assoc,List.singleton_append,vs] using t
end GraphRegularity.Gate.Join.Leaf
