import RankScore
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
inductive State where
  | init (n k : ℕ) (m : Store) (l a : Rows)
  | seed (l : Rows) (s : S)
  | turn (n : ℕ) (m : Store) (l r best : Rows) (x : Store)
  | next (n : ℕ) (m : Store) (r best : Rows) (x : Store)
  | take (n : ℕ) (m : Store) (r best : Rows) (x : Store) (a : Rows)
  | eval (r best : Rows) (x : Store) (s : S)
  | cmp (n : ℕ) (m : Store) (r best a : Rows) (s : Minimum.State)
  | clean (n : ℕ) (m : Store) (r best : Rows) (x : Store) (t : Rows)
  | done (n : ℕ) (m : Store) (best : Rows) (x : Store)
def step : State → Option State
  | .init (n+1) k m l a => some (.init n (k+1) m l (some true :: some true :: a))
  | .init 0 k m l a => some (.seed l (beginAt k m a))
  | .seed l s =>
    match Addr.step s with
    | some t => some (.seed l t)
    | none => match s with
      | .go [] r e [] => some (.turn (r .size) e.mem l [] e.grid e.out)
      | _ => none
  | .turn n m (v::l) r b x => some (.turn n m l (v::r) b x)
  | .turn n m [] r b x => some (.next n m r b x)
  | .next n m (none::r) b x => some (.take n m r b x [none])
  | .next n m [] b x => some (.done n m b x)
  | .take n m (some v::r) b x a => some (.take n m r b x (some v::a))
  | .take n m r b x a => some (.eval r b x (beginAt n m a))
  | .eval r b x s =>
    match Addr.step s with
    | some t => some (.eval r b x t)
    | none => match s with
      | .go [] u e [] => some (.cmp (u .size) e.mem r b e.grid (Minimum.beginMin x e.out))
      | _ => none
  | .cmp n m r b a s =>
    match Minimum.step false s with
    | some t => some (.cmp n m r b a t)
    | none => match s with
      | .done y z => some (if z then .clean n m r a y b else .clean n m r b y a)
      | _ => none
  | .clean n m r b x (_::t) => some (.clean n m r b x t)
  | .clean n m r b x [] => some (.next n m r b x)
  | _ => none
def allPair (n : ℕ) : Pair n := (fun _ => true,fun _ => true)
def start (n : ℕ) (m : Store) (l : Rows) := State.init n 0 m l [none]
theorem initT (n k : ℕ) (m : Store) (l a : Rows) :
    Within step (n+1) (.init n k m l a) (.seed l
      (beginAt (n+k) m (List.replicate (2*n) (some true) ++ a))) := by
  induction n generalizing k a with
  | zero => simp only [zero_add,mul_zero,List.replicate_zero,List.nil_append]; exact .one rfl
  | succ n ih =>
    rw [Nat.succ_add n k,Nat.mul_succ,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
theorem seedT (n : ℕ) (m : Store) (l : Rows) :
    Within step (n+1) (start n m l) (.seed l (beginAt n m (Level.encode (allPair n)))) := by
  have eq : Level.encode (allPair n) = List.replicate (2*n) (some true) ++ [none] := by
    simp [Level.encode,allPair,Gate.row,two_mul]
  rw [eq]
  exact initT _ _ _ _ _
end GraphRegularity.Gate.Rank
