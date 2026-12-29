import PartExpand
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
abbrev Seed := ℕ × Store × Store
def storeInput : Box Base Seed :=
  (exec Launch.code).route (fun (n,h,m) => ((n,h,[],m),())) (fun (n,h,_,m) _ => ((n,h,[],[]),m)) ▷▷
  (exec (Launch.write 0)).route id (fun (n,h,_,d) m => (h,n,m,d)) ▷▷
  (wipe Symbol).route id (fun _ x => x)
def storeCost (n w : ℕ) := Box.join (Launch.price n w) (Box.join (Launch.ticks n w 0) (7*(w+1)))
theorem storeT (A : MatrixQ n) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let h := Launch.header w n C ε
    storeInput.Runs (storeCost n w) (n,h,mcode w A)
      (n,memory w (Calib.input A C ε),record w 0) := by
  intro w h
  let m := memory w (Calib.input A C ε)
  let d := record w 0
  have a : (exec Launch.code).Runs (Launch.price n w) (n,h,[],mcode w A) (n,h,[],m) :=
    ⟨_,Launch.assemble A hc he,rfl,rfl⟩
  have z := Launch.readT (loopReady n).toReady (C:=C) (ε:=ε) (i:=0) (x:=0) (b:=b)
    rfl (by rw [Rat.cast_zero];exact Bits.zero) [] []
  rw [List.append_nil] at z
  have u : (exec (Launch.write 0)).Runs (Launch.ticks n w 0) (n,h,[],[]) (n,h,[],d) := ⟨_,z,rfl,rfl⟩
  have l : h.length=7*(w+1) := by simp only [h,Launch.header,table_length,Launch.fields,List.length_cons,List.length_nil]
  rw [storeInput,storeCost,←l]
  refine Box.Runs.seqT (y:=((n,h,[],[]),m)) ?_ (Box.Runs.seqT (y:=(h,n,m,d)) ?_ ?_)
  · apply Box.wiring _ _ _ () a <;> rfl
  · apply Box.wiring _ _ _ m u <;> rfl
  · apply Box.wiring _ _ _ (n,m,d) (wipeT h) <;> rfl
def stage : Box (Seed × Store) (ℕ × Store × Store × Store × ℕ) :=
  double.route (fun ((n,m,d),t) => (n,(m,d,t))) (fun (n,l) (m,d,t) => ((l,t),n,m,d)) ▷▷
  Count.schedule.route id (fun (t,k) (n,m,d) => (n,m,d,t,k))
def stageCost (n b : ℕ) := Box.join (addCost n) (Count.time n b)
theorem stageT (he : Bits b (ε:ℝ)) (n : ℕ) (m d : Store) :
    let t := Calib.tableE b ε
    stage.Runs (stageCost n b) ((n,m,d),t) (n,m,d,t,Count.limit n ε) := by
  intro t
  unfold stage
  refine Box.Runs.seqT (y:=((n,t),n,m,d)) ?_ ?_
  · apply Box.wiring _ _ _ (m,d,t) (doubleT n) <;> rfl
  · apply Box.wiring _ _ _ (n,m,d) (Count.run n he) <;> rfl
end GraphRegularity.Gate.Trial.Partition
