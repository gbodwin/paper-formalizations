import TrialTau
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def calibrate1  : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,a₀) => ((a₀,[]),(n₀,h₀)))
    (fun (a₀,d₀) (n₀,h₀) => (n₀,h₀,a₀,d₀))
def calibrate2  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,a₀,d₀) => ((h₀,d₀),(n₀,a₀)))
    (fun (h₀,e₀) (n₀,a₀) => (n₀,h₀,a₀,e₀))
def calibrate3  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (exec (tolCode ⋉ .save)).route (fun (n₀,h₀,a₀,e₀) => ((n₀,e₀,[],[]),(h₀,a₀)))
    (fun (n₀,e₀,_,p₀) (h₀,a₀) => (n₀,h₀,a₀,e₀,p₀))
def calibrate4  : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,a₀,e₀,p₀) => (e₀,(n₀,h₀,a₀,p₀)))
    (fun () (n₀,h₀,a₀,p₀) => (n₀,h₀,a₀,p₀))
def calibrate5  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (exec rebuild).route (fun (n₀,h₀,a₀,p₀) => ((n₀,h₀,[],p₀),a₀))
    (fun (n₀,h₀,_,c₀) a₀ => (n₀,h₀,a₀,c₀))
def calibrate6  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,a₀,c₀) => (h₀,(n₀,a₀,c₀)))
    (fun () (n₀,a₀,c₀) => (n₀,c₀,a₀))
def calibrate  :=
  calibrate1 ▷▷ calibrate2 ▷▷ calibrate3 ▷▷ calibrate4 ▷▷ calibrate5 ▷▷ calibrate6
def calibrateCost (n w : ℕ) :=
  let a := n*n*(w+1)
  let h := 5*(w+1)
  let e := h+a
  Box.join (Copy.time a) (Box.join (Copy.time h) (Box.join (tauCost n w) (Box.join (e) (Box.join (rebuildTime n w) ((h))))))
theorem calibrateT {b : ℕ} {ε : ℚ} (ha : WL.Sized b A) (he : Bits b (ε:ℝ))
    (hn : n ≤ b) (hj : 8*κ ≤ b) :
    let w := precision n b
    calibrate.Runs (calibrateCost n w) (base w (8*κ) ε A) (base w (8*κ) (threshold A ε κ) A) := by
  intro w
  let h := header w n (8*κ) ε
  let a := mcode w A
  let e := h++a
  let p := record w (threshold A ε κ)
  let c := header w n (8*κ) (threshold A ε κ)
  have a1 : calibrate1.Runs (Copy.time a.length) (n,h,a) (n,h,a,a) := by
    unfold calibrate1
    apply Box.wiring _ _ _ (n,h) (cloneT a) <;> rfl
  have a2 : calibrate2.Runs (Copy.time h.length) (n,h,a,a) (n,h,a,e) := by
    unfold calibrate2
    apply Box.wiring _ _ _ (n,a) (copyT h a) <;> rfl
  have a3 : calibrate3.Runs (tauCost n w) (n,h,a,e) (n,h,a,e,p) := by
    unfold calibrate3
    apply Box.wiring _ _ _ (h,a) (tauT ha he hj) <;> rfl
  have a4 : calibrate4.Runs (e.length) (n,h,a,e,p) (n,h,a,p) := by
    unfold calibrate4
    apply Box.wiring _ _ _ (n,h,a,p) (wipeT e) <;> rfl
  have a5 : calibrate5.Runs (rebuildTime n w) (n,h,a,p) (n,h,a,c) := by
    unfold calibrate5
    apply Box.wiring _ _ _ a (rebuildT hn hj ε (threshold A ε κ)) <;> rfl
  have a6 : calibrate6.Runs (h.length) (n,h,a,c) (n,c,a) := by
    unfold calibrate6
    apply Box.wiring _ _ _ (n,a,c) (wipeT h) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5.seqT (a6)))))
  simpa only [h,a,e,lenH,lengthM,List.length_append] using! final
end GraphRegularity.Gate.Trial
