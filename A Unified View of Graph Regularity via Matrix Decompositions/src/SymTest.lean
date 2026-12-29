import SymTag
import SymSetup
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
theorem dupM (w : ℕ) (A : MatrixQ n) :
    (copy Symbol).Runs (Copy.time (n*n*(w+1))) (mcode w A,[]) (mcode w A,mcode w A) := by
  simpa only [lengthM] using cloneT (mcode w A)
theorem specLen (w n j : ℕ) (a C ε : ℚ) : (table w (spec n j a C ε)).length = 8*(w+1) := by
  rw [table_length];rfl
theorem padSpec (w n j : ℕ) (a C ε : ℚ) (d : Store) :
    let h := table w (spec n j a C ε)
    (copy Symbol).Runs (Copy.time (8*(w+1))) (h,d) (h,h++d) := by
  simpa only [specLen] using copyT (table w (spec n j a C ε)) d
theorem clearSpec (w j : ℕ) (a C ε : ℚ) (A : MatrixQ n) :
    (wipe Symbol).Runs (8*(w+1)+n*n*(w+1)) (table w (spec n j a C ε) ++ mcode w A) () := by
  simpa only [List.length_append,lengthM,specLen] using wipeT (table w (spec n j a C ε) ++ mcode w A)
theorem dropSpec (w n j : ℕ) (a C ε : ℚ) :
    (wipe Symbol).Runs (8*(w+1)) (table w (spec n j a C ε)) () := by
  simpa only [specLen] using wipeT (table w (spec n j a C ε))
def test1 : Box (ℕ × Store × Store) (ℕ × Store × Store × Bool) :=
  (flag 4 1).route (fun (n₀,h₀,m₀) => (h₀,(n₀,m₀)))
    (fun (h₀,u₀) (n₀,m₀) => (n₀,h₀,m₀,u₀))
def test2 : Box (ℕ × Store × Store × Bool) (ℕ × Store × Store × Bool × Store) :=
  (copy Symbol).route (fun (n₀,h₀,m₀,u₀) => ((m₀,[]),(n₀,h₀,u₀)))
    (fun (m₀,d₀) (n₀,h₀,u₀) => (n₀,h₀,m₀,u₀,d₀))
def test3 : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Store × Bool × Store) :=
  (copy Symbol).route (fun (n₀,h₀,m₀,u₀,d₀) => ((h₀,d₀),(n₀,m₀,u₀)))
    (fun (h₀,r₀) (n₀,m₀,u₀) => (n₀,h₀,m₀,u₀,r₀))
def test4 : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Store × Bool × Store × Store) :=
  (exec (code ⋉ .save)).route (fun (n₀,h₀,m₀,u₀,r₀) => ((n₀,r₀,[],[]),(h₀,m₀,u₀)))
    (fun (n₀,r₀,_,p₀) (h₀,m₀,u₀) => (n₀,h₀,m₀,u₀,r₀,p₀))
def test5 : Box (ℕ × Store × Store × Bool × Store × Store) (ℕ × Store × Store × Bool × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,m₀,u₀,r₀,p₀) => (r₀,(n₀,h₀,m₀,u₀,p₀)))
    (fun () (n₀,h₀,m₀,u₀,p₀) => (n₀,h₀,m₀,u₀,p₀))
def test6 : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Store × Bool × Store) :=
  (exec rebuild).route (fun (n₀,h₀,m₀,u₀,p₀) => ((n₀,h₀,[],p₀),(m₀,u₀)))
    (fun (n₀,h₀,_,t₀) (m₀,u₀) => (n₀,h₀,m₀,u₀,t₀))
def test7 : Box (ℕ × Store × Store × Bool × Store) (ℕ × Store × Bool × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,m₀,u₀,t₀) => (h₀,(n₀,m₀,u₀,t₀)))
    (fun () (n₀,m₀,u₀,t₀) => (n₀,m₀,u₀,t₀))
def test8 : Box (ℕ × Store × Bool × Store) (Bool × Bool × ℕ × Store × Store) :=
  (flag 4 0).route (fun (n₀,m₀,u₀,t₀) => (t₀,(n₀,m₀,u₀)))
    (fun (t₀,v₀) (n₀,m₀,u₀) => (u₀,v₀,n₀,t₀,m₀))
def test := test1 ▷▷ test2 ▷▷ test3 ▷▷ test4 ▷▷ test5 ▷▷ test6 ▷▷ test7 ▷▷ test8
def testCost (n w : ℕ) :=
  Box.join (elapsed w 4 1) (Box.join (Copy.time (n*n*(w+1))) (Box.join (Copy.time (8*(w+1))) (Box.join (cost n w) (Box.join (8*(w+1)+n*n*(w+1)) (Box.join (rebuildTime n w) (Box.join (8*(w+1)) ((elapsed w 4 0))))))))
theorem testT (hA : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ))
    (he : Bits b (ε:ℝ)) (κ : ℕ) :
    let k := wide n b
    let w := wd n k κ
    let j := 8*κ
    let τ := target A a C ε
    test.Runs (testCost n w) (initial w j A a C ε)
      (decide (ε ≤ 1),decide (τ ≤ 0),base w j τ A) := by
  intro k w j τ
  have hp := (show 4 ≤ k by have := extra n b;unfold k;omega).trans (roomK n k κ)
  have inc := (more n b).trans (roomK n k κ)
  let h := table w (spec n j a C ε)
  let m := mcode w A
  let u := decide (ε ≤ 1)
  let v := decide (τ ≤ 0)
  let d := m
  let r := h++m
  let p := record w τ
  let t := header w n j τ
  have u1 : test1.Runs (elapsed w 4 1) (n,h,m) (n,h,m,u) := by
    unfold test1
    apply Box.wiring _ _ _ (n,m) (unitTest (he.mono inc) n j a C) <;> rfl
  have u2 : test2.Runs (Copy.time (n*n*(w+1))) (n,h,m,u) (n,h,m,u,d) := by
    unfold test2
    apply Box.wiring _ _ _ (n,h,u) (dupM w A) <;> rfl
  have u3 : test3.Runs (Copy.time (8*(w+1))) (n,h,m,u,d) (n,h,m,u,r) := by
    unfold test3
    apply Box.wiring _ _ _ (n,m,u) (padSpec w n j a C ε d) <;> rfl
  have u4 : test4.Runs (cost n w) (n,h,m,u,r) (n,h,m,u,r,p) := by
    unfold test4
    apply Box.wiring _ _ _ (h,m,u) (evaluate (hA.mono inc) (ha.mono inc) (hc.mono inc) (he.mono inc) hp j) <;> rfl
  have u5 : test5.Runs (8*(w+1)+n*n*(w+1)) (n,h,m,u,r,p) (n,h,m,u,p) := by
    unfold test5
    apply Box.wiring _ _ _ (n,h,m,u,p) (clearSpec w j a C ε A) <;> rfl
  have u6 : test6.Runs (rebuildTime n w) (n,h,m,u,p) (n,h,m,u,t) := by
    unfold test6
    apply Box.wiring _ _ _ (m,u) (retag (hasRoom n k κ) (roomJ n k κ) a C ε τ) <;> rfl
  have u7 : test7.Runs (8*(w+1)) (n,h,m,u,t) (n,m,u,t) := by
    unfold test7
    apply Box.wiring _ _ _ (n,m,u,t) (dropSpec w n j a C ε) <;> rfl
  have u8 : test8.Runs (elapsed w 4 0) (n,m,u,t) (u,v,n,t,m) := by
    unfold test8
    apply Box.wiring _ _ _ (n,m,u) (isZero ((targetBits hA ha hc he).mono (roomK n k κ)) n j) <;> rfl
  exact u1.seqT (u2.seqT (u3.seqT (u4.seqT (u5.seqT (u6.seqT (u7.seqT (u8)))))))

end GraphRegularity.Gate.Trial.Symmetric
