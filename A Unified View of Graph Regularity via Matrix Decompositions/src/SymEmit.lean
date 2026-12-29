import SymWrite
import SymRender
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
abbrev Two := Grid × Store × Grid × Store
abbrev Saved := ℕ × ℕ × Store × Store × Store × Store × Store × Two
def saved (w j : ℕ) (τ : ℚ) (A : MatrixQ n) (D : Machine.Record n) : Saved :=
  (D.len,n,header w n j τ,vcode w D.weights,mcode w A,mcode w (result D.t),
    mcode w (diff A D.weights (result D.t)),streams D.t w)
def emit1 : Box (ℕ × ℕ × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Store × Grid × Store) :=
  (exec (tile (Orbit.read 0))).route (fun (r₀,n₀,h₀,m₀,y₀,g₀,d₀) => ((n₀,h₀,[],[]),(r₀,m₀,y₀,g₀,d₀)))
    (fun (n₀,h₀,_,z₀) (r₀,m₀,y₀,g₀,d₀) => (r₀,n₀,h₀,z₀,m₀,y₀,g₀,d₀))
def emit2 : Box (ℕ × ℕ × Store × Store × Store × Store × Grid × Store) (ℕ × ℕ × Store × Store × Store × Store × Two) :=
  (turn.repeatK).route (fun (r₀,n₀,h₀,z₀,m₀,y₀,g₀,d₀) => ((r₀,n₀,h₀,z₀,g₀,d₀,[],[],[],[]),(m₀,y₀)))
    (fun (r₀,n₀,h₀,f₀,_,_,p₀) (m₀,y₀) => (r₀,n₀,h₀,y₀,m₀,f₀,p₀))
def emit3 : Box (ℕ × ℕ × Store × Store × Store × Store × Two) (ℕ × ℕ × Store × Store × Store × Store × Store × Two) :=
  (render).route (fun (r₀,n₀,h₀,y₀,m₀,f₀,p₀) => ((n₀,h₀,y₀,m₀,f₀),(r₀,p₀)))
    (fun (n₀,h₀,y₀,m₀,f₀,u₀) (r₀,p₀) => (r₀,n₀,h₀,y₀,m₀,f₀,u₀,p₀))
def emit := emit1 ▷▷ emit2 ▷▷ emit3
def emitCost (n w : ℕ) :=
  Box.join (blankCost n w) (Box.join (Box.repeatTime (n^2) (turnCost n w)) ((renderCost n w)))
theorem emitT (ha : WL.Sized k A) {D : Machine.Record n} (hd : Room k D)
    (κ j : ℕ) (τ : ℚ) :
    let w := wd n k κ
    emit.Runs (emitCost n w) (win w j τ A D) (saved w j τ A D) := by
  intro w
  let r := D.len
  let h := header w n j τ
  let m := mcode w A
  let y := vcode w D.weights
  let g := masks D.t
  let d := coeffs w D.t
  let z := mcode w (0 : MatrixQ n)
  let f := mcode w (result D.t)
  let p := streams D.t w
  let u := mcode w (diff A D.weights (result D.t))
  have hf : WL.Sized (bits n k κ) (result D.t) :=
    (bounded D.t hd.2.2 (all r)).mono (space (by simpa [all,r] using Nat.mul_le_mul_left 2 hd.1))
  have u1 : emit1.Runs (blankCost n w) (r,n,h,m,y,g,d) (r,n,h,z,m,y,g,d) := by
    unfold emit1
    apply Box.wiring _ _ _ (r,m,y,g,d) (blank n (bits n k κ) j τ) <;> rfl
  have u2 : emit2.Runs (Box.repeatTime (n^2) (turnCost n w)) (r,n,h,z,m,y,g,d) (r,n,h,y,m,f,p) := by
    unfold emit2
    apply Box.wiring _ _ _ (m,y) (writeT D.t hd.2.2 hd.1 κ j τ) <;> rfl
  have u3 : emit3.Runs (renderCost n w) (r,n,h,y,m,f,p) (r,n,h,y,m,f,u,p) := by
    unfold emit3
    apply Box.wiring _ _ _ (r,p) (renderT (ha.mono (roomK n k κ)) (hd.2.1.mono (weightSpace n k κ)) hf j τ) <;> rfl
  exact u1.seqT (u2.seqT (u3))

end GraphRegularity.Gate.Trial.Symmetric
