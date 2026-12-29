import TrialCompute
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b : ℕ} {A F : MatrixQ n} {z : DistQ n}
def prepare1  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,z₀,a₀,f₀) => ((f₀,[]),(n₀,h₀,z₀,a₀)))
    (fun (f₀,d₀) (n₀,h₀,z₀,a₀) => (n₀,h₀,z₀,a₀,f₀,d₀))
def prepare2  : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,d₀) => ((a₀,d₀),(n₀,h₀,z₀,f₀)))
    (fun (a₀,e₀) (n₀,h₀,z₀,f₀) => (n₀,h₀,z₀,a₀,f₀,e₀))
def prepare3  : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,e₀) => ((z₀,e₀),(n₀,h₀,a₀,f₀)))
    (fun (z₀,t₀) (n₀,h₀,a₀,f₀) => (n₀,h₀,z₀,a₀,f₀,t₀))
def prepare4  : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,t₀) => ((h₀,t₀),(n₀,z₀,a₀,f₀)))
    (fun (h₀,r₀) (n₀,z₀,a₀,f₀) => (n₀,h₀,z₀,a₀,f₀,r₀))
def prepare5 (p : Bool) : Box (ℕ × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store × Store) :=
  (exec (tile (query p))).route (fun (n₀,h₀,z₀,a₀,f₀,r₀) => ((n₀,r₀,[],[]),(h₀,z₀,a₀,f₀)))
    (fun (n₀,r₀,_,m₀) (h₀,z₀,a₀,f₀) => (n₀,h₀,z₀,a₀,f₀,r₀,m₀))
def prepare6  : Box (ℕ × Store × Store × Store × Store × Store × Store) (ℕ × Store × Store × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,z₀,a₀,f₀,r₀,m₀) => (r₀,(n₀,h₀,z₀,a₀,f₀,m₀)))
    (fun () (n₀,h₀,z₀,a₀,f₀,m₀) => (n₀,h₀,z₀,a₀,f₀,m₀))
def prepare (p : Bool) :=
  prepare1 ▷▷ prepare2 ▷▷ prepare3 ▷▷ prepare4 ▷▷ (prepare5 p) ▷▷ prepare6
def prepareCost (n w : ℕ) (p : Bool) :=
  let f := n*n*(w+1)
  let a := f
  let zc := n*(w+1)
  let h := 5*(w+1)
  let r := h+(zc+(a+f))
  Box.join (Copy.time f) (Box.join (Copy.time a) (Box.join (Copy.time zc) (Box.join (Copy.time h) (Box.join (matCost n w p) ((r))))))
theorem prepareT [NeZero n] (hn : n ≤ b) (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (j : ℕ) (τ : ℚ) (p : Bool) :
    let w := precision n b
    let h := header w n j τ
    let zc := vcode w z
    let a := mcode w A
    let f := mcode w F
    let m := mcode w (result p A z F)
    (prepare p).Runs (prepareCost n w p) (n,h,zc,a,f) (n,h,zc,a,f,m) := by
  intro w h zc a f m
  let e := a++f
  let t := zc++e
  let r := h++t
  have u := compute hn ha hz hf j τ p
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
  have a5 : (prepare5 p).Runs (matCost n w p) (n,h,zc,a,f,r) (n,h,zc,a,f,r,m) := by
    unfold prepare5
    apply Box.wiring _ _ _ (h,zc,a,f) (u) <;> rfl
  have a6 : prepare6.Runs (r.length) (n,h,zc,a,f,r,m) (n,h,zc,a,f,m) := by
    unfold prepare6
    apply Box.wiring _ _ _ (n,h,zc,a,f,m) (wipeT r) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  simpa only [r,t,e,h,zc,a,f,List.length_append,lengthM,lenX,lenH] using! final
end GraphRegularity.Gate.Trial
