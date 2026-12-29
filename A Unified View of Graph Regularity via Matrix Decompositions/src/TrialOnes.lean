import TrialSearch
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def ones := exec (each .i (Orbit.value 1))
def onesCost (n w : ℕ) := eachTime n (Orbit.spent n w 1)
theorem onesT (n b j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    ones.Runs (onesCost n w) (n,h,[],[]) (n,h,[],vcode w (fun _ : Fin n => 1)) := by
  intro w h
  let e : Env := ⟨h,[],[]⟩
  have u := batch (n:=n) (r:=fresh n) (e:=e) .i rfl (by decide) rfl
    (fun _ => record w 1) (a:=Orbit.value 1)
    (k:=Orbit.spent n w 1) (by
      intro i t
      have h := (loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)
      have a := Orbit.readT (w:=w) (e:=store e t) (xs:=Orbit.fields n j τ) h (i:=1) (x:=1) rfl rfl
      exact commit a WL.oneBit (Nat.zero_le _))
  rw [←vcode_eq] at u
  apply execT
  simpa only [store,e,List.append_nil] using! u
def double : Box ℕ (ℕ × ℕ) where
  S := S
  start n := .go [.add .size .ptr] (fresh n) ⟨[],[],[]⟩ []
  step := Addr.step
  out
    | .go [] r _ [] => some (r .size,r .ptr)
    | _ => none
theorem doubleT (n : ℕ) : double.Runs (addCost n) n (n,n) := by
  have t := Addr.copyT (fresh n) ⟨[],[],[]⟩ [] .size .ptr (by decide) []
  exact ⟨_,t,rfl,by simp [double,put,fresh]⟩
end GraphRegularity.Gate.Trial
