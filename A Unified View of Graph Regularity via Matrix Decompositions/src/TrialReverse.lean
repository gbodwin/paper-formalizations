import TrialFlat
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
inductive Blocks where
  | read (m t y : Store)
  | move (m t y : Store)
  | done (y : Store)
def reverseBlocks : Box Store Store where
  S := Blocks
  start m := .read m [] []
  step
    | .read (.inr d::m) t y => some (.read m (.inr d::t) y)
    | .read (.inl s::m) t y => some (.move m t (.inl s::y))
    | .move m (d::t) y => some (.move m t (d::y))
    | .move m [] y => some (.read m [] y)
    | .read [] [] y => some (.done y)
    | _ => none
  out
    | .done y => some y
    | _ => none
theorem readBlock (w a d : ℕ) (s : Bool) (m t y : Store) :
    Within reverseBlocks.step (w+1) (Blocks.read (digits w a d ++ .inl s::m) t y)
      (.move m ((digits w a d).reverse ++ t) (.inl s::y)) := by
  induction w generalizing a d t with
  | zero => exact .one rfl
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)
theorem moveBlock (m t y : Store) :
    Within reverseBlocks.step (t.length+1) (Blocks.move m t y)
      (.read m [] (t.reverse++y)) := by
  induction t generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def blocksCost (k w : ℕ) := k*(w+1+(w+1))+1
theorem blocks (w : ℕ) (xs : List ℚ) (y : Store) :
    Within reverseBlocks.step (blocksCost xs.length w) (Blocks.read (table w xs) [] y)
      (.done (xs.reverse.flatMap (record w) ++ y)) := by
  induction xs generalizing y with
  | nil => rw [blocksCost,List.length_nil,zero_mul,zero_add];exact .one rfl
  | cons a xs ih =>
    let s := decide (a.num < 0)
    let t := digits w a.num.natAbs a.den
    have u := readBlock w a.num.natAbs a.den s (table w xs) [] y
    have v := moveBlock (table w xs) t.reverse (.inl s::y)
    rw [List.append_nil] at u
    rw [List.length_reverse,show t.length=w from digits_length _ _ _,List.reverse_reverse] at v
    rw [List.length_cons,show blocksCost (xs.length+1) w=w+1+(w+1)+blocksCost xs.length w by
      unfold blocksCost;ring]
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      table_cons,record,List.singleton_append]
    exact (u.trans v).trans (ih _)
theorem reverseT (w : ℕ) (A : MatrixQ n) :
    reverseBlocks.Runs (blocksCost (n*n) w) (mcode w A) (coeffs w (entries A).t) := by
  have u := blocks w (Compact.matrix A) []
  rw [Compact.matrix_len,Compact.matrix_eq,List.append_nil,←exactCoeffs] at u
  exact ⟨_,u,rfl,rfl⟩
end GraphRegularity.Gate.Trial
