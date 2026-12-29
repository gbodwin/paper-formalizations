import LearnCalc
namespace GraphRegularity.Gate.LearnRun.Feed
open Machine Addr Orbit Cost
inductive State where
  | join (n : ℕ) (x p : Store) (s : Copy.State Symbol)
  | pay (h x p : Store) (s : Calc.State)
  | flip (n : ℕ) (h x p t a : Store)
  | push (n : ℕ) (h x t a : Store)
  | more (n : ℕ) (h x t a : Store)
  | save (n : ℕ) (h t a : Store)
  | run (h : Store) (s : Calc.State)
  | done (n : ℕ) (h y : Store)
def step : State → Option State
  | .join n x p s =>
    match Copy.step s with
    | some t => some (.join n x p t)
    | none => match s with
      | .done h u => some (.pay h x p (Calc.start LearnRun.pay n u))
      | _ => none
  | .pay h x p s =>
    match Calc.step s with
    | some t => some (.pay h x p t)
    | none => match s with
      | .done n a => some (.flip n h x p [] a)
      | _ => none
  | .flip n h x (v::p) t a => some (.flip n h x p (v::t) a)
  | .flip n h x [] t a => some (.push n h x t a)
  | .push n h x (v::t) a => some (.push n h x t (v::a))
  | .push n h x [] a => some (.more n h x [] a)
  | .more n h (v::x) t a => some (.more n h x (v::t) a)
  | .more n h [] t a => some (.save n h t a)
  | .save n h (v::t) a => some (.save n h t (v::a))
  | .save n h [] a => some (.run h (Calc.start LearnRun.update n a))
  | .run h s =>
    match Calc.step s with
    | some t => some (.run h t)
    | none => match s with
      | .done n y => some (.done n h y)
      | _ => none
  | _ => none
variable (n : ℕ) (h x p t a : Store)
theorem flipT :
    Within step (p.length+1) (.flip n h x p t a) (.push n h x (p.reverse ++ t) a) := by
  induction p generalizing t with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem pushT :
    Within step (t.length+1) (.push n h x t a) (.more n h x [] (t.reverse ++ a)) := by
  induction t generalizing a with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem moreT :
    Within step (x.length+1) (.more n h x t a) (.save n h (x.reverse ++ t) a) := by
  induction x generalizing t with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem saveT :
    Within step (t.length+1) (.save n h t a) (.run h (Calc.start LearnRun.update n (t.reverse ++ a))) := by
  induction t generalizing a with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem assemble :
    Within step (Copy.time p.length+Copy.time x.length)
      (.flip n h x p [] a) (.run h (Calc.start LearnRun.update n (x ++ (p ++ a)))) := by
  have l := flipT n h x p [] a
  have u := pushT n h x p.reverse a
  have c := moreT n h x [] (p++a)
  have v := saveT n h x.reverse (p++a)
  rw [List.append_nil] at l c
  rw [List.length_reverse,List.reverse_reverse] at u v
  exact (l.trans u).trans (c.trans v)
end GraphRegularity.Gate.LearnRun.Feed
