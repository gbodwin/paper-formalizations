import TrialCheck
import TrialFactor
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b : ℕ} {τ v : ℚ}
def judge1  : Box (ℕ × Store × Bool × Store) (ℕ × Store × Bool × Store) :=
  (copy Symbol).route (fun (n₀,h₀,s₀,p₀) => ((h₀,p₀),(n₀,s₀)))
    (fun (h₀,e₀) (n₀,s₀) => (n₀,h₀,s₀,e₀))
def judge2  : Box (ℕ × Store × Bool × Store) (ℕ × Store × Bool × Store × Store) :=
  (exec (compareCode ⋉ .save)).route (fun (n₀,h₀,s₀,e₀) => ((n₀,e₀,[],[]),(h₀,s₀)))
    (fun (n₀,e₀,_,d₀) (h₀,s₀) => (n₀,h₀,s₀,e₀,d₀))
def judge3  : Box (ℕ × Store × Bool × Store × Store) (ℕ × Store × Bool × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,s₀,e₀,d₀) => (e₀,(n₀,h₀,s₀,d₀)))
    (fun () (n₀,h₀,s₀,d₀) => (n₀,h₀,s₀,d₀))
def judge4  : Box (ℕ × Store × Bool × Store) (ℕ × Store × Bool × Bool) :=
  (sign).route (fun (n₀,h₀,s₀,d₀) => (d₀,(n₀,h₀,s₀)))
    (fun b₀ (n₀,h₀,s₀) => (n₀,h₀,b₀,s₀))
def judge5  : Box (ℕ × Store × Bool × Bool) (ℕ × Store × Bool × Store) :=
  (factorBox).route (fun (n₀,h₀,b₀,s₀) => ((n₀,h₀,b₀,s₀),()))
    (fun (n₀,h₀,b₀,c₀) () => (n₀,h₀,b₀,c₀))
def judge  :=
  judge1 ▷▷ judge2 ▷▷ judge3 ▷▷ judge4 ▷▷ judge5
def judgeCost (n w : ℕ) :=
  let h := 5*(w+1)
  let e := h+(w+1)
  Box.join (Copy.time h) (Box.join (cmpCost n w) (Box.join (e) (Box.join (w+1) ((fCost n w)))))
theorem judgeT (ht : Bits b (τ:ℝ)) (hv : Bits b ((|v|:ℚ):ℝ)) (n j : ℕ) :
    let w := precision n b
    let h := header w n j τ
    let s := decide (v<0)
    let p := record w |v|
    let b := decide (|v| ≤ 2*τ)
    let c := record w (factorQ τ v)
    judge.Runs (judgeCost n w) (n,h,s,p) (n,h,b,c) := by
  intro w h s p b' c
  let e := h++p
  let d := record w (τ+τ-|v|)
  have u := compareT ht hv n j
  have a1 : judge1.Runs (Copy.time h.length) (n,h,s,p) (n,h,s,e) := by
    unfold judge1
    apply Box.wiring _ _ _ (n,s) (copyT h p) <;> rfl
  have a2 : judge2.Runs (cmpCost n w) (n,h,s,e) (n,h,s,e,d) := by
    unfold judge2
    apply Box.wiring _ _ _ (h,s) (u.1) <;> rfl
  have a3 : judge3.Runs (e.length) (n,h,s,e,d) (n,h,s,d) := by
    unfold judge3
    apply Box.wiring _ _ _ (n,h,s,d) (wipeT e) <;> rfl
  have a4 : judge4.Runs (w+1) (n,h,s,d) (n,h,b',s) := by
    unfold judge4
    apply Box.wiring _ _ _ (n,h,s) (u.2) <;> rfl
  have a5 : judge5.Runs (fCost n w) (n,h,b',s) (n,h,b',c) := by
    unfold judge5
    apply Box.wiring _ _ _ () (factorT ht n j v) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4.seqT (a5))))
  simpa only [e,h,p,List.length_append,lenH,record,digits_length,List.length_cons,List.length_nil] using! final
end GraphRegularity.Gate.Trial
