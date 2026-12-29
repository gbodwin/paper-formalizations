import BatchOrder
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
inductive Horner where
  | read (t : Tape) (v : ℕ)
  | twice (t : Tape) (v a : ℕ)
  | done (v : ℕ)
def parse : Horner → Option Horner
  | .read (b::t) v => some (.twice t v (if b then 1 else 0))
  | .read [] v => some (.done v)
  | .twice t (v+1) a => some (.twice t v (a+2))
  | .twice t 0 a => some (.read t a)
  | _ => none
theorem twiceT (t : Tape) (v a : ℕ) :
    Within parse (v+1) (.twice t v a) (.read t (a+2*v)) := by
  induction v generalizing a with
  | zero => rw [mul_zero];exact .one rfl
  | succ v ih =>
    rw [show a+2*(v+1) = a+2+2*v by omega]
    exact .cons rfl (ih _)
theorem parseT (t r : Tape) :
    Within parse (t.length*(val t+1+1)) (.read (t.reverse++r) 0) (.read r (val t)) := by
  induction t generalizing r with
  | nil => exact .exactT (.refl _)
  | cons v t ih =>
    rw [List.length_cons,Nat.succ_mul,List.reverse_cons,List.append_assoc,List.singleton_append,val]
    have g := twiceT r (val t) (if v then 1 else 0)
    cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at g ⊢
    · exact ((ih (false::r)).trans (.cons rfl g)).mono (by gcongr <;> omega)
    · exact ((ih (true::r)).trans (.cons rfl g)).mono (by gcongr <;> omega)
theorem convert {k w : ℕ} (h : k < 2^w) :
    Within parse (w*(k+1+1)+1) (.read (bits w k).reverse 0) (.done k) := by
  have a := parseT (bits w k) []
  rw [List.append_nil,exactBits h,size] at a
  exact a.trans (.one rfl)
end GraphRegularity.Gate.Select
