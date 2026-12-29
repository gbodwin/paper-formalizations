import PartScale
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
inductive Tot where
  | read (x r : Store) (k : ℕ) (t : Tape)
  | parse (x r : Store) (k : ℕ) (u : Select.Horner)
  | add (x r : Store) (k i : ℕ)
  | flip (x r : Store) (k : ℕ)
  | done (k : ℕ) (r : Store)
def read : Box Store (ℕ × Store) where
  S := Tot
  start x := .read x [] 0 []
  step
    | .read (.inr (a,b)::x) r k t => some (.read x (.inr (a,b)::r) k (a::t))
    | .read (.inl a::x) r k t => some (.parse x (.inl a::r) k (.read t 0))
    | .read [] r k [] => some (.flip r [] k)
    | .parse x r k u =>
      match Select.parse u with
      | some v => some (.parse x r k v)
      | none => match u with
        | .done i => some (.add x r k i)
        | _ => none
    | .add x r k (i+1) => some (.add x r (k+1) i)
    | .add x r k 0 => some (.read x r k [])
    | .flip (a::x) r k => some (.flip x (a::r) k)
    | .flip [] r k => some (.done k (Compact.pack [0,1] ++ r))
    | _ => none
  out
    | .done k r => some (k,r)
    | _ => none
theorem readDigits (w i j : ℕ) (x r : Store) (k : ℕ) (t : Tape) :
    Within read.step w (Tot.read (digits w i j ++ x) r k t)
      (.read x ((digits w i j).reverse++r) k ((Gate.bits w i).reverse++t)) := by
  induction w generalizing i j r t with
  | zero => exact .exactT (.refl _)
  | succ w ih =>
    simp only [digits,Gate.bits,List.reverse_cons,List.append_assoc,
      List.cons_append]
    exact .cons rfl (ih _ _ _ _)
theorem readAdd (x r : Store) (k i : ℕ) :
    Within read.step (i+1) (Tot.add x r k i) (.read x r (k+i) []) := by
  induction i generalizing k with
  | zero => exact .one rfl
  | succ i ih =>
    rw [show k+(i+1)=k+1+i by omega]
    exact .cons rfl (ih _)
theorem readFlip (x r : Store) (k : ℕ) :
    Within read.step (x.length+1) (Tot.flip x r k) (.done k (Compact.pack [0,1] ++ (x.reverse++r))) := by
  induction x generalizing r with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
end GraphRegularity.Gate.Trial.Partition.Linear
