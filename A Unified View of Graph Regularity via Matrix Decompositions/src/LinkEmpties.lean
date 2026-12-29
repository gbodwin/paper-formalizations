import LinkEmptyRaw
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Empty
open Algorithmic Calibrated
def equalSides (n : ℕ) : Ratio.Solver (Fin n) := fun _ _ => side n
theorem zero (h : has g = false) (ε : ℚ) :
    Ratio.schemes (pack (graphQ g)) ε (ε*m (pack (graphQ g))/2) (equalSides n) := by
  rw [flat h]
  have s (S : Finset (Fin n)) : Dynamic.score (0 : Mat (Fin n)) S = 0 := by simp [Dynamic.score,rect]
  simp [Ratio.schemes,Ratio.additive,Ratio.relative,m,total,bis,free,equalSides,(half n).1,
    Dynamic.signed,s]
def guard (P : Box Raw Answer) : Box Raw Answer :=
  test ▷▷ (P.branch deliver).route (fun x => (x,())) (fun y _ => Sum.elim id id y)
variable {P : Box Raw Answer} {g : Fin n → Fin n → Bool} {t : ℕ} {v : Answer}
def overhead (n k κ : ℕ) := Box.join (Copy.time (2*(n*n))) (deliverCost n k κ)
theorem nonempty (a : has g) (h : P.Runs t (raw k κ ε (graphQ g)) v) :
    (guard P).Runs (overhead n k κ+t) (raw k κ ε (graphQ g)) v := by
  have l := testT k κ ε g
  rw [a] at l
  unfold guard
  apply Box.Runs.mono (k:=Box.join (Copy.time (2*(n*n))) t)
  · refine l.seqT ?_
    apply Box.wiring _ _ _ () (Box.Runs.yes deliver h) <;> rfl
  · unfold overhead Box.join;omega
theorem empty (P : Box Raw Answer) (a : has g = false) (he : Bits k (ε:ℝ)) (κ : ℕ) :
    (guard P).Runs (overhead n k κ) (raw k κ ε (graphQ g))
      (Key.Finish.graph g,true,Gate.mask (Key.vs n) (side n)) := by
  have l := testT k κ ε g
  rw [a] at l
  refine l.seqT ?_
  apply Box.wiring _ _ _ () (Box.Runs.no P (deliverT he g κ)) <;> rfl
open Growth in
theorem overheadG : Growth.Poly (fun p => overhead p.1 p.2.1 p.2.2) :=
  g_Trial_Box_join (g_Copy_time (mul (constant 2) (mul first first))) delivery
end Empty
end GraphRegularity.Gate.Trial.Handoff
