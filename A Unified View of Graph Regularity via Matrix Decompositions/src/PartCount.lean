import PartHalf
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Count
def floor : Box Store (Store × Tape) where
  S := Depth.State
  start := Depth.start
  step := Depth.step
  out
    | .done m x => some (m,x)
    | _ => none
def schedule : Box (ℕ × Store) (Store × ℕ) :=
  floor.route (fun (n,t) => (t,n)) (fun (t,x) n => ((n,x),t)) ▷▷
    parse.route id (fun k t => (t,k))
def time (n b : ℕ) := Box.join (Depth.cost b) (ticks n (Depth.width b))
def rounds (ε : ℚ) := Occ.depth false ε (Occ.count ε)
def limit (n : ℕ) (ε : ℚ) := min n (rounds ε)
theorem run (n : ℕ) (he : Bits b (ε:ℝ)) :
    let t := Calib.tableE b ε
    schedule.Runs (time n b) (n,t) (t,limit n ε) := by
  intro t
  let x := (Gate.bits (Depth.width b) (Occ.count ε)).reverse
  obtain ⟨a,u⟩ := Depth.count he
  have f : floor.Runs (Depth.cost b) t (t,x) := ⟨_,u,rfl,rfl⟩
  have h : limit n ε = min n (Occ.count ε/2) := by
    unfold limit rounds Occ.depth Occ.count
    simp only [Bool.false_eq_true,↓reduceIte,min_eq_right (Nat.div_le_self _ _)]
  rw [h,schedule]
  refine Box.Runs.seqT (y:=((n,x),t)) ?_ ?_
  · apply Box.wiring _ _ _ n f <;> rfl
  · apply Box.wiring _ _ _ t (parseT n a) <;> rfl
theorem cap [NeZero n] (q : OracleQ n) (U : ℕ) (A : MatrixQ n) (η ε : ℚ) :
    Occ.generate (Equiv.refl _) q U A false η (limit n ε) =
      Occ.generate (Equiv.refl _) q U A false η (rounds ε) := by
  have h := NeZero.pos n
  unfold limit
  by_cases hk : rounds ε < n
  · rw [min_eq_right hk.le]
  · rw [min_eq_left (le_of_not_gt hk)]
    simp [Occ.generate,h,show 0 < rounds ε by omega,hk]
end Count
end GraphRegularity.Gate.Trial.Partition
