import ScalarMachine
namespace GraphRegularity.Gate.Program
open Machine
abbrev Code := List (Sum Symbol Op)
def push (p : Store) : Code := p.map Sum.inl
def code (w : ℕ) : Expr → Code
  | .lit x => push (record w x).reverse
  | .binary op a b => code w a ++ (code w b ++ [.inr op])

inductive State where
  | next (src : Code) (d : Store)
  | right (src : Code) (op : Op) (d : Store) (p q : Tape)
  | left (src : Code) (op : Op) (y : Word) (d : Store) (w : ℕ) (p q : Tape)
  | run (src : Code) (d : Store) (u : Scalar.State)
  | write (src : Code) (d : Store) (p q : Tape)
  | done (out : Store)
deriving Repr

def step : State → Option State
  | .next [] d => some (.done d)
  | .next (.inl v::s) d => some (.next s (v::d))
  | .next (.inr op::s) d => some (.right s op d [] [])
  | .right s op (.inr (a,b)::d) p q => some (.right s op d (a::p) (b::q))
  | .right s op (.inl z::d) p q => some (.left s op ⟨z,p,q⟩ d 0 [] [])
  | .left s op y (.inr (a,b)::d) w p q => some (.left s op y d (w+1) (a::p) (b::q))
  | .left s op y (.inl z::d) w p q => some (.run s d (Scalar.start w op ⟨z,p,q⟩ y))
  | .run s d u =>
    match Scalar.step u with
    | some t => some (.run s d t)
    | none => match u with
      | .done x => some (.write s (.inl x.neg::d) x.num x.den)
      | _ => none
  | .write s d (x::p) (y::q) => some (.write s (.inr (x,y)::d) p q)
  | .write s d [] [] => some (.next s d)
  | _ => none

variable (s : Code) (op : Op) (y : Word)
theorem pushT (a d : Store) :
    Trace step a.length (.next (push a ++ s) d) (.next s (a.reverse ++ d)) := by
  induction a generalizing d with
  | nil => exact .refl _
  | cons x a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem rightT (w x z : ℕ) (d : Store) (p q : Tape) :
    Trace step w (.right s op (digits w x z ++ d) p q)
      (.right s op d ((bits w x).reverse ++ p) ((bits w z).reverse ++ q)) := by
  induction w generalizing x z p q with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,bits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _ _)
theorem leftT (w x z k : ℕ) (d : Store) (p q : Tape) :
    Trace step w (.left s op y (digits w x z ++ d) k p q)
      (.left s op y d (k+w) ((bits w x).reverse ++ p) ((bits w z).reverse ++ q)) := by
  induction w generalizing x z k p q with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,bits,List.cons_append,List.reverse_cons,List.append_assoc]
    rw [← add_assoc k,add_right_comm k]
    exact .cons rfl (ih _ _ _ _ _)
theorem writeT (w x z : ℕ) (d : Store) (p q : Tape) :
    Trace step w (.write s d ((bits w x).reverse ++ p) ((bits w z).reverse ++ q))
      (.write s (digits w x z ++ d) p q) := by
  induction w generalizing x z p q with
  | zero => exact .refl _
  | succ w ih =>
    simp only [digits,bits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact (ih _ _ _ _).trans (.cons rfl (.refl _))
end GraphRegularity.Gate.Program
