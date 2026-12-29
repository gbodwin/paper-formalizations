import AddrFork
import AddrScore
namespace GraphRegularity.Gate.Key
open Machine
inductive Div where
  | next (s : Store) (out : Tape)
  | take (s : Store) (out a b : Tape)
  | flip (s : Store) (out a b p q : Tape)
  | run (s : Store) (out : Tape) (v : Divider.State)
  | save (s : Store) (out q r b : Tape)
  | done (out : Tape)
deriving Repr
def step : Div → Option Div
  | .next [] t => some (.done t)
  | .next (v::s) t => some (.take (v::s) t [] [])
  | .take (.inr (x,y)::s) t a b => some (.take s t (x::a) (y::b))
  | .take (.inl false::s) t a b => some (.flip s t a b [] [])
  | .flip s t (x::a) (y::b) p q => some (.flip s t a b (x::p) (y::q))
  | .flip s t [] [] p q => some (.run s t (.init p q [] []))
  | .run s t v =>
    match Divider.step v with
    | some u => some (.run s t u)
    | none => match v with
      | .done q r b => some (.save s t q r b)
      | _ => none
  | .save s t (x::q) (_::r) (_::b) => some (.save s (x::t) q r b)
  | .save s t [] [] [] => some (.next s t)
  | _ => none

variable (s : Store) (t : Tape)
theorem readT (w x y : ℕ) (a b : Tape) :
    Trace step (w+1) (.take (digits w x y ++ .inl false::s) t a b)
      (.flip s t ((bits w x).reverse ++ a) ((bits w y).reverse ++ b) [] []) := by
  induction w generalizing x y a b with
  | zero => exact .cons rfl (.refl _)
  | succ w ih =>
    simp only [digits,bits,List.reverse_cons,List.append_assoc,List.cons_append]
    exact .cons rfl (ih _ _ _ _)
theorem flipT (a b p q : Tape) (h : a.length = b.length) :
    Trace step (a.length+1) (.flip s t a b p q)
      (.run s t (.init (a.reverse ++ p) (b.reverse ++ q) [] [])) := by
  induction a generalizing b p q with
  | nil => cases b <;> first | exact .cons rfl (.refl _) | simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq,List.reverse_cons,List.append_assoc,
        List.singleton_append] at h ⊢
      exact .cons rfl (ih _ _ _ h)
theorem saveT (q r b : Tape) (u : q.length = r.length) (v : q.length = b.length) :
    Trace step (q.length+1) (.save s t q r b) (.next s (q.reverse ++ t)) := by
  induction q generalizing r b t with
  | nil => simp [eq_comm (a := (0:ℕ))] at u v; subst r b; exact .cons rfl (.refl _)
  | cons x q ih =>
    cases r <;> cases b <;> simp at u v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _ _ u v)

theorem encodeVal (a : Tape) : bits a.length (val a) = a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,val,bits,show (b.toNat+2*val a)/2 = val a by cases b <;> simp; omega,ih]
    cases b <;> simp

theorem floorEq {x : ℚ} {w : ℕ} (h : Fits w (rep x)) (p : 0 ≤ x) :
    x.num.natAbs/x.den = ⌊x⌋₊ := by
  have z := congrArg Prod.fst (round_spec h).1
  have u : x.num.natAbs < 2^w := h.1
  simpa only [Machine.rounds,rep,ite_eq_right (not_lt.mpr (Rat.num_nonneg.mpr p)),
    (split_spec u x.den_pos).1] using z
end GraphRegularity.Gate.Key
