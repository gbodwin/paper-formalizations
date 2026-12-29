import LearnReward
import OrbitTest
namespace GraphRegularity.Gate.LearnRun.Pass
open Machine Addr Orbit Cost
inductive State where
  | seed (n : ℕ) (m : Store) (s : Copy.State Symbol)
  | play (m h : Store) (s : S)
  | clone (n : ℕ) (m h x : Store) (s : Copy.State Symbol)
  | prepend (n : ℕ) (m x p : Store) (s : Copy.State Symbol)
  | inspect (h x p : Store) (s : Check.State)
  | erase (n : ℕ) (m h x p v q : Store)
  | feed (m : Store) (s : Feed.State)
  | blend (m h x p : Store) (s : S)
  | clean (n : ℕ) (m h x p q y : Store)
  | done (n : ℕ) (m h : Store) (stop : Bool) (y : Store)
def step : State → Option State
  | .seed n m s =>
    match Copy.step s with
    | some t => some (.seed n m t)
    | none => match s with
      | .done h x => some (.play m h (.go [Play.program] (fresh n) ⟨x,[],[]⟩ []))
      | _ => none
  | .play m h s =>
    match Addr.step s with
    | some t => some (.play m h t)
    | none => match s with
      | .go [] r ⟨x,[],p⟩ [] => some (.clone (r .size) m h x (.flip p [] []))
      | _ => none
  | .clone n m h x s =>
    match Copy.step s with
    | some t => some (.clone n m h x t)
    | none => match s with
      | .done p t => some (.prepend n m x p (.flip h [] t))
      | _ => none
  | .prepend n m x p s =>
    match Copy.step s with
    | some t => some (.prepend n m x p t)
    | none => match s with
      | .done h q => some (.inspect h x p (Check.beginWith n q m))
      | _ => none
  | .inspect h x p s =>
    match Check.step s with
    | some t => some (.inspect h x p t)
    | none => match s with
      | .done n q m (some v) => some (.erase n m h x p v q)
      | .done n q m none => some (.blend m h x p (.go [code false] (fresh n) ⟨q,[],[]⟩ []))
      | _ => none
  | .erase n m h x p v (_::q) => some (.erase n m h x p v q)
  | .erase n m h x p v [] => some (.feed m (Feed.beginWith n h x p v))
  | .feed m s =>
    match Feed.step s with
    | some t => some (.feed m t)
    | none => match s with
      | .done n h y => some (.done n m h false y)
      | _ => none
  | .blend m h x p s =>
    match Addr.step s with
    | some t => some (.blend m h x p t)
    | none => match s with
      | .go [] r ⟨q,[],y⟩ [] => some (.clean (r .size) m h x p q y)
      | _ => none
  | .clean n m h (_::x) p q y => some (.clean n m h x p q y)
  | .clean n m h [] (_::p) q y => some (.clean n m h [] p q y)
  | .clean n m h [] [] (_::q) y => some (.clean n m h [] [] q y)
  | .clean n m h [] [] [] y => some (.done n m h true y)
  | _ => none
variable (n : ℕ) (m h x p v q y : Store)
theorem eraseT :
    Within step (q.length+1) (.erase n m h x p v q) (.feed m (Feed.beginWith n h x p v)) := by
  induction q with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem cleanT :
    Within step (q.length+1+p.length+x.length) (.clean n m h x p q y) (.done n m h true y) := by
  induction x with
  | cons _ _ ih => exact .cons rfl ih
  | nil =>
    induction p with
    | cons _ _ ih => exact .cons rfl ih
    | nil =>
      induction q with
      | nil => exact .one rfl
      | cons _ _ ih => exact .cons rfl ih
end GraphRegularity.Gate.LearnRun.Pass
