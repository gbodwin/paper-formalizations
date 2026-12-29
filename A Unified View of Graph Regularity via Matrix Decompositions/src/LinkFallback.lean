import LinkGenerate
import LinkSuccess
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def allInput : Box Task (ℕ × Rows × Tape) :=
  drainN.route id (fun _ y => y) ▷▷
  (wipe Symbol).route (fun (n,h,a) => (h,(n,a))) (fun _ y => y) ▷▷
  graph.route (fun (n,a) => (a,n)) (fun t n => (n,t)) ▷▷
  Exhaust.generate.route id (fun (n,d) t => (n,d,t))
def allCost (n w : ℕ) := Box.join (n+1) (Box.join (5*(w+1)) (Box.join (graphCost n w) (Exhaust.buildCost n)))
theorem allT (hw : 0 < w) (g : Fin n → Fin n → Bool) (j : ℕ) (τ : ℚ) :
    allInput.Runs (allCost n w) (task w j (n+1) τ (graphQ g))
      (n,Pool.input (Key.vs n) (TableRun.allSides (Key.vs n)),Key.Finish.graph g) := by
  let h := LearnRun.header w n j τ
  let a := mcode w (graphQ g)
  let t := Key.Finish.graph g
  rw [allCost,←show h.length=5*(w+1) by simp [h,LearnRun.header,Orbit.fields,table_length];ring,allInput]
  refine Box.Runs.seqT (y:=(n,h,a)) ?_ (Box.Runs.seqT (y:=(n,a)) ?_ (Box.Runs.seqT (y:=(n,t)) ?_ ?_))
  · apply Box.wiring _ _ _ (n,h,a) (drainNT (n+1)) <;> rfl
  · apply Box.wiring _ _ _ (n,a) (wipeT h) <;> rfl
  · apply Box.wiring _ _ _ n (graphT hw g) <;> rfl
  · apply Box.wiring _ _ _ t (Exhaust.generateT n) <;> rfl
def score (m b : Bool) : Box (ℕ × Rows × Tape) Answer where
  S := Run.State
  start x := Run.beginRun x.1 x.2.1 x.2.2
  step := Run.step m b
  out
    | .done g ok v => some (g,ok,v)
    | _ => none
def fallback (m b : Bool) := allInput ▷▷ score m b
def fallbackCost (n w : ℕ) := Box.join (allCost n w) (Run.duration n (2^n))
theorem fallbackT [NeZero n] (hw : 0 < w) (g : Fin n → Fin n → Bool) (j : ℕ) (τ : ℚ) (m b : Bool) :
    (fallback m b).Runs (fallbackCost n w) (task w j (n+1) τ (graphQ g))
      (answer m g (result m b g none)) := by
  have z := Run.close (Key.vs n) (List.nodup_finRange _) (Key.Finish.fullList _) g m b
    (TableRun.allSides (Key.vs n))
  dsimp only at z
  rw [TableRun.all_length,show (Key.vs n).length=n by simp [Key.vs]] at z
  exact (allT hw g j τ).seqT (Q:=score m b) ⟨_,z,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
