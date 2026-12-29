import TrialClock
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def count (p : Bool) : Box (ℕ × Store) (ℕ × Store × ℕ) where
  S := Select.Count
  start := fun (n,h) => .sum (.go [clock p] (fresh n) ⟨h,[],[]⟩ [])
  step := Select.count
  out
    | .done n h k => some (n,h,k)
    | _ => none
def countCost (n w k : ℕ) := clockTime n w+(Key.per w+1+(w*(k+1+1)+1+1+1)+1)
theorem countT {b : ℕ} (hn : n ≤ b) (j : ℕ) (τ : ℚ) (p : Bool) :
    let w := precision n b
    let m := header w n j τ
    (count p).Runs (countCost n w (bound p n)) (n,m) (n,m,bound p n) := by
  intro w m
  obtain ⟨g,h⟩ := clockT hn j τ p
  have a := h.lift (g:=Select.count) Select.Count.sum (by intro i t e;simp only [Select.count,e])
  have v := (Key.convert [(bound p n:ℚ)] (w:=w) (by simpa using g) []).lift
    (g:=Select.count) (.div n m) (by intro i t e;simp only [Select.count,e])
  have ok := Key.small g
  simp only [List.length_singleton,one_mul,Key.packed,List.flatMap_singleton,List.append_nil,
    Nat.floor_natCast] at v ok
  rw [show table w [(bound p n:ℚ)] = record w (bound p n) by simp [table]] at v
  have l := (Select.convert ok).lift (g:=Select.count) (.parse n m) (by intro i t e;simp only [Select.count,e])
  exact ⟨Select.Count.done n m (bound p n),a.trans (.cons rfl ((Within.exactT v).trans
    (.cons rfl (l.trans (.one rfl))))),rfl,rfl⟩
def reset : Box (ℕ × Store) (ℕ × Store × Store) :=
  (exec (Train.initCode false)).route (fun (n,h) => ((n,h,[],[]),())) (fun (n,h,_,x) _ => (n,h,x))
theorem resetT {b : ℕ} (hn : n ≤ b) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ
    reset.Runs (Train.initCost n w) (n,m) (n,m,vcode w (0 : DistQ n)) := by
  intro w m
  have u : (exec (Train.initCode false)).Runs (Train.initCost n w) (n,m,[],[])
      (n,m,[],vcode w (0 : DistQ n)) := ⟨_,Train.initial hn j τ false,rfl,rfl⟩
  unfold reset
  apply Box.wiring _ _ _ () u <;> rfl
end GraphRegularity.Gate.Trial
