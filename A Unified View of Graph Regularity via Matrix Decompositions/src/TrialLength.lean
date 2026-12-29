import TrialCount
import TrialOuter
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
abbrev Task := ℕ × ℕ × Store × Store
abbrev Base := ℕ × Store × Store
def task (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) : Task :=
  (r,n,header w n j τ,mcode w A)
def startLength : Box Task (ℕ × Live) :=
  (count true).route (fun (r,n,h,a) => ((n,h),(r,a))) (fun (n,h,t) (r,a) => ((n,h),(t,r,a))) ▷▷
  reset.route id (fun (n,h,x) (t,r,a) => (t,r,n,h,a,x))
def startCost (n w : ℕ) := Box.join (countCost n w (Algorithmic.trials n)) (Train.initCost n w)
theorem startLengthT {b : ℕ} (hn : n ≤ b) (j r : ℕ) (τ : ℚ) (A : MatrixQ n) :
    let w := precision n b
    startLength.Runs (startCost n w) (task w j r τ A) (Algorithmic.trials n,live w j r τ A 0) := by
  intro w
  let h := header w n j τ
  let a := mcode w A
  unfold startLength
  apply Box.Runs.seqT (y:=((n,h),Algorithmic.trials n,r,a))
  · apply Box.wiring _ _ _ (r,a) (countT hn j τ true) <;> rfl
  · apply Box.wiring _ _ _ (Algorithmic.trials n,r,a) (resetT hn j τ) <;> rfl

def retire : Box (Won ⊕ Live) (Won ⊕ Task) where
  S := Won ⊕ Live
  start := id
  step
    | .inr (r,n,h,a,_::x) => some (.inr (r,n,h,a,x))
    | _ => none
  out
    | .inr (r,n,h,a,[]) => some (.inr (r+1,n,h,a))
    | .inl y => some (.inl y)
    | _ => none
theorem wipeLive (r n : ℕ) (h a x : Store) :
    retire.Runs x.length (.inr (r,n,h,a,x)) (.inr (r+1,n,h,a)) := by
  suffices v : Within retire.step x.length (.inr (r,n,h,a,x)) (.inr (r,n,h,a,[])) from
    ⟨_,v,rfl,rfl⟩
  induction x with
  | nil => exact .exactT (.refl _)
  | cons _ _ ih => exact .cons rfl ih
def endLength (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) : Option (Machine.Record n) → Won ⊕ Task
  | none => .inr (task w j (r+1) τ A)
  | some D => .inl (win w j τ A D)
theorem retireT (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) (y : DistQ n) (d : Option (Machine.Record n)) :
    retire.Runs (n*(w+1)) (endPass w j r τ A y d) (endLength w j r τ A d) := by
  cases d with
  | none =>
    have t := wipeLive r n (header w n j τ) (mcode w A) (vcode w y)
    rw [lenX] at t
    exact t
  | some D => exact ⟨Sum.inl (win w j τ A D),(Within.exactT (.refl _)).mono (Nat.zero_le _),rfl,rfl⟩
end GraphRegularity.Gate.Trial
