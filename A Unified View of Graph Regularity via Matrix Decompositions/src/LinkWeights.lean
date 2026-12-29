import LinkTarget
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def widen1  : Box (ℕ × ℕ × ℕ × Store) (ℕ × ℕ × ℕ × Store) :=
  (extend).route (fun (n₀,w₀,d₀,y₀) => ((n₀,w₀,d₀),y₀))
    (fun (n₀,d₀,z₀) y₀ => (n₀,d₀,z₀,y₀))
def widen2  : Box (ℕ × ℕ × ℕ × Store) (ℕ × ℕ × Store × Store) :=
  (encode).route (fun (n₀,d₀,z₀,y₀) => (d₀,(n₀,z₀,y₀)))
    (fun c₀ (n₀,z₀,y₀) => (n₀,z₀,c₀,y₀))
def widen3  : Box (ℕ × ℕ × Store × Store) (ℕ × ℕ × Store) :=
  (move Symbol).route (fun (n₀,z₀,c₀,y₀) => ((c₀,y₀),(n₀,z₀)))
    (fun x₀ (n₀,z₀) => (n₀,z₀,x₀))
def widen4  : Box (ℕ × ℕ × Store) (ℕ × ℕ × Store) :=
  (Pad.send).route (fun (n₀,z₀,x₀) => ((z₀,x₀),n₀))
    (fun (z₀,m₀) n₀ => (n₀,z₀,m₀))
def widen  :=
  widen1 ▷▷ widen2 ▷▷ widen3 ▷▷ widen4
def widenCost (n w d : ℕ) :=
  let z := target n w d
  let c := d+1+1
  Box.join (extendCost n w d) (Box.join (encodeCost d) (Box.join (Copy.time c) ((Pad.padTime n z))))
theorem widenT {v : DistQ n} (hv : Legal n w v) (d : ℕ) :
    let z := target n w d
    let m := Balanced.Buffer.buf z d v
    widen.Runs (widenCost n w d) (n,w,d,vcode w v) (n,z,m) := by
  intro z m
  let y := vcode w v
  let c := Pad.gridCode d
  have l : w ≤ z := by unfold z target Key.width Expr.width room;omega
  have a : d+1 ≤ z := by unfold z target Key.width Expr.width room;omega
  have a1 : widen1.Runs (extendCost n w d) (n,w,d,y) (n,d,z,y) := by
    unfold widen1
    apply Box.wiring _ _ _ y (extendT n w d) <;> rfl
  have a2 : widen2.Runs (encodeCost d) (n,d,z,y) (n,z,c,y) := by
    unfold widen2
    apply Box.wiring _ _ _ (n,z,y) (encodeT d) <;> rfl
  have a3 : widen3.Runs (Copy.time c.length) (n,z,c,y) (n,z,(c++y)) := by
    unfold widen3
    apply Box.wiring _ _ _ (n,z) (moveT c y) <;> rfl
  have a4 : widen4.Runs (Pad.padTime n z) (n,z,(c++y)) (n,z,m) := by
    unfold widen4
    apply Box.wiring _ _ _ n (Pad.prepare l a hv.fit) <;> rfl
  have final := a1.seqT (a2.seqT (a3.seqT (a4)))
  rw [show c.length=d+1+1 by simp [c,Pad.gridCode,record]] at final
  exact final
end GraphRegularity.Gate.Trial.Handoff
