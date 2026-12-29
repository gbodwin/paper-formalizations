import PartStrong
import PartCount
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def depthInput : Box (ℕ × Store) (ℕ × Store) where
  S := Compact.State
  start x := .next x.1 x.2 []
  step := Compact.step
  out
    | .done j y => some (j,y)
    | _ => none
def inflate := Trial.expand
def expand : Box Prepared (Base × Store) :=
  depthInput.route (fun (n,w,k,h,m,t) => ((k,t),(n,w,h,m))) (fun (k,t) x => (k,x,t)) ▷▷
    drainN.route id (fun _ y => y) ▷▷ inflate.carry Store
def expandCost (n b : ℕ) :=
  Box.join (Compact.time 2 (Depth.width b)) (Box.join (Depth.width b) (Compact.charge n 7 (Calib.width n b)))
theorem expandT (ha : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    expand.Runs (expandCost n b) (ready b A C ε) ((n,Launch.header w n C ε,mcode w A),Calib.tableE b ε) := by
  intro w
  let t := Calib.tableE b ε
  let p := (n,w,Compact.pack (Launch.fields n C ε),Compact.pack (Compact.matrix A))
  have a : ∀ x ∈ [1,ε], Fits (Depth.width b) (rep x) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact fits_bits WL.oneBit
    · exact fits_bits (he.mono (Nat.le_add_left _ _))
  have d : depthInput.Runs (Compact.time 2 (Depth.width b))
      (Depth.width b,Compact.pack [1,ε]) (Depth.width b,t) := ⟨_,Compact.execute _ a,rfl,rfl⟩
  have l := ((Calib.larger n b).trans (Weak.roomInput n _)).trans (Weak.roomScore n _)
  have v := Compact.prepare (fun n h m => (n,h,m)) (fun _ => none) _ A (Compact.Graph.header n hc he)
    (Compact.matrix_fit A ha l)
  have f : inflate.Runs (Compact.charge n 7 w) p (n,Launch.header w n C ε,mcode w A) :=
    ⟨_,v,rfl,rfl⟩
  unfold expand
  refine Box.Runs.seqT (y:=(Depth.width b,p,t)) ?_ (Box.Runs.seqT ?_ (f.keep t))
  · apply Box.wiring _ _ _ p d <;> rfl
  · apply Box.wiring _ _ _ (p,t) (drainNT _) <;> rfl
end GraphRegularity.Gate.Trial.Partition
