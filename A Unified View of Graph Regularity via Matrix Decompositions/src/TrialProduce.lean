import TrialVectors
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {n b k : ℕ} {x z : DistQ n}
def produce1  : Box (ℕ × Store × Store) (ℕ × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,z₀) => ((h₀,z₀),n₀))
    (fun (h₀,e₀) n₀ => (n₀,h₀,e₀))
def produce2  : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) :=
  (writeW).route (fun (n₀,h₀,e₀) => ((n₀,e₀,[],[]),h₀))
    (fun (n₀,e₀,_,y₀) h₀ => (n₀,h₀,e₀,y₀))
def produce3  : Box (ℕ × Store × Store × Store) (ℕ × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,e₀,y₀) => (e₀,(n₀,h₀,y₀)))
    (fun () (n₀,h₀,y₀) => (n₀,h₀,y₀))
def produce  :=
  produce1 ▷▷ produce2 ▷▷ produce3
def produceCost (n w : ℕ) :=
  let h := 5*(w+1)
  let e := h+n*(w+1)
  Box.join (Copy.time h) (Box.join (weightCost n w) ((e)))
theorem produceT (hn : n ≤ b) (hz : WL.Sized b z) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let h := header w n j τ
    let zc := vcode w z
    let y := vcode w (weightsQ z)
    produce.Runs (produceCost n w) (n,h,zc) (n,h,y) := by
  intro w h zc y
  let e := h++zc
  have a1 : produce1.Runs (Copy.time h.length) (n,h,zc) (n,h,e) := by
    unfold produce1
    apply Box.wiring _ _ _ n (copyT h zc) <;> rfl
  have a2 : produce2.Runs (weightCost n w) (n,h,e) (n,h,e,y) := by
    unfold produce2
    apply Box.wiring _ _ _ h (writeWT hn hz j τ) <;> rfl
  have a3 : produce3.Runs (e.length) (n,h,e,y) (n,h,y) := by
    unfold produce3
    apply Box.wiring _ _ _ (n,h,y) (wipeT e) <;> rfl
  have final := a1.seqT (a2.seqT (a3))
  simpa only [e,h,zc,List.length_append,lenH,lenX] using! final
end GraphRegularity.Gate.Trial
