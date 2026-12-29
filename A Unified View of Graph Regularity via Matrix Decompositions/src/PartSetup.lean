import PartLoad
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
abbrev Prepared := ℕ × ℕ × ℕ × Store × Store × Store
def setup : Box Loaded Prepared :=
  Size.plan.run.route (fun (n,b,h,m,t) => ((n,b,0),(h,m,t))) (fun (a,w) y => (a,w,y)) ▷▷
  Size.header.run.route id (fun ((n,b,_),k) (w,h,m,t) => (b,n,w,k,h,m,t)) ▷▷
  drainN.route id (fun _ y => y)
def setupCost (n b : ℕ) :=
  Box.join (Size.plan.ticks (n,b,0)) (Box.join (Size.header.ticks (n,b,0)) b)
def prepare := load ▷▷ setup
def price (n b : ℕ) := Box.join (loadCost n b) (setupCost n b)
def ready (b : ℕ) (A : MatrixQ n) (C ε : ℚ) : Prepared :=
  (n,Calib.width n b,Depth.width b,Compact.pack (Launch.fields n C ε),Compact.pack (Compact.matrix A),
    Compact.pack [1,ε])
theorem setupT (b : ℕ) (A : MatrixQ n) (C ε : ℚ) :
    setup.Runs (setupCost n b) (loaded b A C ε) (ready b A C ε) := by
  let h := Compact.pack (Launch.fields n C ε)
  let m := Compact.pack (Compact.matrix A)
  let t := Compact.pack [1,ε]
  let w := Calib.width n b
  unfold setup
  refine Box.Runs.seqT (y:=((n,b,0),w,h,m,t)) ?_ (Box.Runs.seqT (y:=(b,ready b A C ε)) ?_ ?_)
  · apply Box.wiring _ _ _ (h,m,t) (Size.plan.proof (n,b,0)) <;> rfl
  · apply Box.wiring _ _ _ (w,h,m,t) (Size.header.proof (n,b,0)) <;> rfl
  · apply Box.wiring _ _ _ (ready b A C ε) (drainNT b) <;> rfl
theorem prepareT (A : MatrixQ n) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    prepare.Runs (price n b) (source b A C ε) (ready b A C ε) :=
  (loadT A hc he).seqT (setupT b A C ε)
end GraphRegularity.Gate.Trial.Partition
