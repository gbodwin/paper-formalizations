import LinkCeiling
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model
def multiple : Unary.Plan := 4*Unary.dim*Unary.bound
def compute : Box (ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  double.route (fun (n,r) => (n,r)) (fun (n,k) r => (k,(n,r))) ▷▷
  depth.carry (ℕ × ℕ) ▷▷
  multiple.run.route (fun (h,n,r) => ((r,h,0),n)) (fun ((r,h,_),d) n => (h,(n,r,d))) ▷▷
  drainN.route id (fun _ y => y)
def computation (n r : ℕ) :=
  let h := Nat.clog 2 n
  Box.join (addCost n) (Box.join (depthCost n) (Box.join (multiple.ticks (r,h,0)) h))
theorem computeT (n : ℕ) [NeZero n] (r : ℕ) :
    compute.Runs (computation n r) (n,r) (n,r,multiplier n r) := by
  let h := Nat.clog 2 n
  let d := multiplier n r
  unfold compute
  refine Box.Runs.seqT ?_ (((depthT n).keep (n,r)).seqT (Box.Runs.seqT (y:=(h,n,r,d)) ?_ ?_))
  · apply Box.wiring _ _ _ r (doubleT n) <;> rfl
  · apply Box.wiring _ _ _ n (multiple.proof (r,h,0)) <;> rfl
  · apply Box.wiring _ _ _ (n,r,d) (drainNT h) <;> rfl
end Model
end GraphRegularity.Gate.Trial.Handoff
