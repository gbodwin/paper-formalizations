import LinkModelGrid
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

abbrev Sheet := ℕ × ℕ × ℕ × Store × Store × Grid × Tape
def sheet (p : Params) (w : ℕ) (v : DistQ n) (C : Fin r → Cut (Fin n)) (g : Fin n → Fin n → Bool) : Sheet :=
  (n,r,w,vcode w p.row,vcode w v,hist reply C,Key.Finish.graph g)
def send : Box Sheet Job :=
  resolution.route (fun (n,r,w,u,y,i,t) => ((n,r,w,u),(y,i,t))) (fun (n,r,w,d) (y,i,t) => (n,r,w,d,y,i,t)) ▷▷
  widen.route (fun (n,r,w,d,y,i,t) => ((n,w,d,y),(r,i,t))) (fun (n,z,h) (r,i,t) => (i,n,r,z,h,t)) ▷▷
  unpack.route id (fun a (n,r,z,h,t) => (n,r,z,h,a,t))
def sendCost (n r w d : ℕ) := Box.join (resolutionCost n r w d)
  (Box.join (widenCost n w d) (orderCost n r))
theorem sendT [NeZero n] {p : Params} {v : DistQ n} (hp : Legal 4 w p.row) (hv : Legal n w v)
    (C : Fin r → Cut (Fin n)) (g : Fin n → Fin n → Bool) :
    let d := cells p n r
    let z := target n w d
    send.Runs (sendCost n r w d) (sheet p w v C g)
      (n,r,z,Balanced.Buffer.buf z d v,Key.fields C,Key.Finish.graph g) := by
  intro d z
  let y := vcode w v
  let i := hist reply C
  let t := Key.Finish.graph g
  let h := Balanced.Buffer.buf z d v
  unfold send
  refine Box.Runs.seqT (y:=(n,r,w,d,y,i,t)) ?_ (Box.Runs.seqT (y:=(i,n,r,z,h,t)) ?_ ?_)
  · apply Box.wiring _ _ _ (y,i,t) (resolutionT hp n r) <;> rfl
  · apply Box.wiring _ _ _ (r,i,t) (widenT hv d) <;> rfl
  · apply Box.wiring _ _ _ (n,r,z,h,t) (unpackT C) <;> rfl
def optimize (m b : Bool) := send ▷▷ route m b ▷▷ clean
def time (n r w d : ℕ) := Box.join (sendCost n r w d)
  (Box.join (routeCost n r (room w d) d) (cleanCost n r (room w d)))
theorem optimizeT [NeZero n] {p : Params} {v : DistQ n} (hp : Legal 4 w p.row) (hv : Legal n w v)
    (C : Fin r → Cut (Fin n)) (g : Fin n → Fin n → Bool) (m b : Bool) :
    let d := Dynamic.grid r n p.K p.eps
    let T := Key.Finish.victor m b g (TableRun.build v C d (Balanced.tree n)).1
    (optimize m b).Runs (time n r w d) (sheet p w v C g) (answer m g T) := by
  rw [←exactGrid]
  intro d T
  exact (sendT hp hv C g).seqT ((routeT C m b (input hv d) g).seqT
    (cleanT v C (room w d) d (answer m g T)))
end Model
end GraphRegularity.Gate.Trial.Handoff
