import LinkEmptyHalf
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Empty
def deliver : Box Raw Answer :=
  setup Unary.standard ▷▷ expand ▷▷
  (wipe Symbol).route (fun (n,h,x) => (h,(n,x))) (fun _ v => v) ▷▷
  divide.route id (fun m x => (x,m)) ▷▷ graph.route id (fun g m => (g,true,m))
def deliverCost (n k κ : ℕ) :=
  let w := wd n k κ
  Box.join (setupTime Unary.standard n k κ) (Box.join (Compact.charge n 5 w)
    (Box.join (5*(w+1)) (Box.join (n+1) (graphCost n w))))
theorem deliverT (he : Bits k (ε:ℝ)) (g : Fin n → Fin n → Bool) (κ : ℕ) :
    deliver.Runs (deliverCost n k κ) (raw k κ ε (graphQ g))
      (Key.Finish.graph g,true,Gate.mask (Key.vs n) (side n)) := by
  let w := wd n k κ
  let h := LearnRun.header w n (8*κ) ε
  let x := mcode w (graphQ g)
  let m := Gate.mask (Key.vs n) (side n)
  have u := setupT Unary.standard k κ ε (graphQ g)
  rw [Unary.standardV] at u
  have l : h.length=5*(w+1) := by simp [h,LearnRun.header,Orbit.fields];ring
  unfold deliver deliverCost
  refine u.seqT ((expandT (graphSize g k) he κ).seqT (Box.Runs.seqT (y:=(n,x)) ?_
    (Box.Runs.seqT (y:=(x,m)) ?_ ?_)))
  · rw [←l]
    apply Box.wiring _ _ _ (n,x) (wipeT h) <;> rfl
  · apply Box.wiring _ _ _ x (divideT n) <;> rfl
  · apply Box.wiring _ _ _ m (graphT (w:=w) (Nat.succ_pos _) g) <;> rfl
open Growth in
theorem delivery : Growth.Poly (fun p => deliverCost p.1 p.2.1 p.2.2) := by
  have w := g_Trial_wd first second third
  have a := add w (constant 1)
  have t := mul first first
  have c := add (mul t a) (add (add t (constant 1)) (constant 1))
  exact g_Trial_Box_join (setupG standardG) (g_Trial_Box_join (g_Compact_charge first (constant 5) w)
    (g_Trial_Box_join (mul (constant 5) a) (g_Trial_Box_join (add first (constant 1)) c)))
end Empty
end GraphRegularity.Gate.Trial.Handoff
