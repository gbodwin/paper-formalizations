import GateTrace
namespace GraphRegularity.Gate
inductive MulState where
  | prep (x src a y : Tape)
  | outer (x a y : Tape)
  | add (b carry : Bool) (x a y p q : Tape)
  | back (x p q a y : Tape)
  | out (a : Tape)
deriving Repr

def mulStep : MulState → Option MulState
  | .prep x (d::ds) a y => some (.prep x ds (false::a) (d::y))
  | .prep x [] a y => some (.outer x a y)
  | .outer (b::bs) a y => some (.add b false bs (false::a) y [] [])
  | .outer [] a (_::y) => some (.outer [] a y)
  | .outer [] a [] => some (.out a)
  | .add b c x (i::a) (j::y) p q =>
      some (.add b (high i (b && j) c) x a y (sumBit i (b && j) c::p) (j::q))
  | .add _ c x [] [] p q => some (.back x (c::p) (false::q) [] [false])
  | .back x (i::p) (j::q) a y => some (.back x p q (i::a) (j::y))
  | .back x [] [] a y => some (.outer x a y)
  | _ => none

def startMul (x y : Tape) := MulState.prep x y [] [false]

theorem prepTrace (x s a y : Tape) :
    Trace mulStep (s.length+1) (.prep x s a y)
      (.outer x (List.replicate s.length false ++ a) (s.reverse ++ y)) := by
  induction s generalizing a y with
  | nil => exact .cons rfl (.refl _)
  | cons d ds ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [List.replicate_succ']
    rw [List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _)

theorem backTrace (x p q a y : Tape) (e : p.length = q.length) :
    Trace mulStep (p.length+1) (.back x p q a y)
      (.outer x (p.reverse ++ a) (q.reverse ++ y)) := by
  induction p generalizing q a y with
  | nil => cases q <;> simp at e; exact .cons rfl (.refl _)
  | cons i p ih =>
    cases q with
    | nil => simp at e
    | cons j q =>
      simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .cons rfl (ih _ _ _ (by simpa using e))

theorem addTrace (b c : Bool) (x a y p q : Tape) (e : a.length = y.length) :
    ∃ z : Tape, z.length = a.length + 1 ∧
      val z = val a + b.toNat * val y + c.toNat ∧
      Trace mulStep (a.length+1) (.add b c x a y p q)
        (.back x (z.reverse ++ p) (false::(y.reverse ++ q)) [] [false]) := by
  induction a generalizing c y p q with
  | nil =>
    cases y <;> simp at e
    exact ⟨[c],rfl,by simp [val],.cons rfl (.refl _)⟩
  | cons i a ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      obtain ⟨z,hz,v,t⟩ := ih (high i (b && j) c) y (sumBit i (b && j) c::p)
        (j::q) (by simpa using e)
      refine ⟨sumBit i (b && j) c::z,by simp [hz],?_,?_⟩
      · have h := adder i (b && j) c
        rw [val,val,val,v]
        cases b <;> simp at h ⊢ <;> omega
      · simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
        exact .cons rfl t

end GraphRegularity.Gate
