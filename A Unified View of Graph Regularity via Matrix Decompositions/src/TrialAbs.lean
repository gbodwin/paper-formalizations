import TrialWire
namespace GraphRegularity.Gate.Trial
inductive AbsState where
  | scan (a b : Store)
  | back (s : Bool) (b a : Store)
  | done (s : Bool) (a : Store)
def absolute : Box Store (Bool × Store) where
  S := AbsState
  start a := .scan a []
  step
    | .scan (.inr x::a) b => some (.scan a (.inr x::b))
    | .scan (.inl s::a) b => some (.back s b (.inl false::a))
    | .back s (x::b) a => some (.back s b (x::a))
    | .back s [] a => some (.done s a)
    | _ => none
  out
    | .done s a => some (s,a)
    | _ => none
theorem scanT (z : Bool) (w x y : ℕ) (b : Store) :
    Trace absolute.step (w+1) (AbsState.scan (digits w x y ++ [.inl z]) b)
      (.back z ((digits w x y).reverse ++ b) [.inl false]) := by
  induction w generalizing x y b with
  | zero => exact .cons rfl (.refl _)
  | succ w ih =>
    simp only [digits,List.cons_append,List.reverse_cons,List.append_assoc]
    exact .cons rfl (ih _ _ _)
theorem backT (z : Bool) (a b : Store) :
    Trace absolute.step (a.length+1) (AbsState.back z a b) (.done z (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .cons rfl (.refl _)
  | cons x a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem absT (w : ℕ) (x : ℚ) :
    absolute.Runs (w+1+(w+1)) (record w x) (decide (x<0),record w |x|) := by
  have a := scanT (decide (x.num < 0)) w x.num.natAbs x.den []
  have b := backT (decide (x.num < 0)) (digits w x.num.natAbs x.den).reverse [.inl false]
  rw [List.append_nil] at a
  rw [List.length_reverse,digits_length,List.reverse_reverse] at b
  have eq : record w |x| = digits w x.num.natAbs x.den ++ [.inl false] := by
    have h := Rat.num_nonneg.mpr (abs_nonneg x)
    unfold record
    rw [decide_eq_false (not_lt.mpr h)]
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    · simp [abs_of_nonpos p]
  rw [eq,show decide (x<0)=decide (x.num<0) by simp [Rat.num_neg]]
  exact ⟨_,.exactT (a.trans b),rfl,rfl⟩
end GraphRegularity.Gate.Trial
