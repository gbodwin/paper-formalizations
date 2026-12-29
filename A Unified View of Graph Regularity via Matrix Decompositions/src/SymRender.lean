import SymResidual
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def render5 : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store × Store) :=
  (exec (tile cell)).route (fun (n₀,h₀,z₀,a₀,f₀,r₀) => ((n₀,r₀,[],[]),(h₀,z₀,a₀,f₀)))
    (fun (n₀,r₀,_,m₀) (h₀,z₀,a₀,f₀) => (n₀,h₀,z₀,a₀,f₀,r₀,m₀))
def render :=
  prepare1 ▷▷ prepare2 ▷▷ prepare3 ▷▷ prepare4 ▷▷ (render5) ▷▷ prepare6
def renderCost (n w : ℕ) :=
  let f := n*n*(w+1)
  let a := f
  let zc := n*(w+1)
  let h := 5*(w+1)
  let r := h+(zc+(a+f))
  Box.join (Copy.time f) (Box.join (Copy.time a) (Box.join (Copy.time zc) (Box.join (Copy.time h) (Box.join (tileTicks n w) ((r))))))
theorem renderT (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let zc := vcode w z
    let a := mcode w A
    let f := mcode w F
    let m := mcode w (diff A z F)
    (render).Runs (renderCost n w) (n,h,zc,a,f) (n,h,zc,a,f,m) := by
  intro w h zc a f m
  let e := a++f
  let t := zc++e
  let r := h++t
  have u := diffT ha hz hf j τ
  simp only [pair,input_eq,List.append_assoc] at u
  have a1 : prepare1.Runs (Copy.time f.length) (n,h,zc,a,f) (n,h,zc,a,f,f) := by
    unfold prepare1
    apply Box.wiring _ _ _ (n,h,zc,a) (cloneT f) <;> rfl
  have a2 : prepare2.Runs (Copy.time a.length) (n,h,zc,a,f,f) (n,h,zc,a,f,e) := by
    unfold prepare2
    apply Box.wiring _ _ _ (n,h,zc,f) (copyT a f) <;> rfl
  have a3 : prepare3.Runs (Copy.time zc.length) (n,h,zc,a,f,e) (n,h,zc,a,f,t) := by
    unfold prepare3
    apply Box.wiring _ _ _ (n,h,a,f) (copyT zc e) <;> rfl
  have a4 : prepare4.Runs (Copy.time h.length) (n,h,zc,a,f,t) (n,h,zc,a,f,r) := by
    unfold prepare4
    apply Box.wiring _ _ _ (n,zc,a,f) (copyT h t) <;> rfl
  have a5 : (render5).Runs (tileTicks n w) (n,h,zc,a,f,r) (n,h,zc,a,f,r,m) := by
    unfold render5
    apply Box.wiring _ _ _ (h,zc,a,f) (u) <;> rfl
  have a6 : prepare6.Runs (r.length) (n,h,zc,a,f,r,m) (n,h,zc,a,f,m) := by
    unfold prepare6
    apply Box.wiring _ _ _ (n,h,zc,a,f,m) (wipeT r) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  simpa only [r,t,e,h,zc,a,f,List.length_append,lengthM,lenX,lenH] using! final
end GraphRegularity.Gate.Trial.Symmetric
