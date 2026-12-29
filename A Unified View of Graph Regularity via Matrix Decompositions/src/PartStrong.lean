import PartSetup
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
abbrev Output := ℕ × Bool × Rows × Store × GraphOut.Scratch × Store × Rows
def produced (w : ℕ) (Y : Occ.Result (Fin n)) (y : Output) :=
  ∃ f z m g, y = (n,f,GraphOut.labels f Y.partition,GraphOut.tables w Y,z,m,g)
def engine (o : Weak.Port α) : Box Prepared Output where
  S := Compact.Graph.Entry α
  start x := Compact.Graph.start α x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  step := Compact.Graph.step o
  out
    | .active (.run (.done n f a t z m g)) => some (n,f,a,t,z,m,g)
    | _ => none
def strong (o : Weak.Port α) := prepare ▷▷ engine o
def strongCost (n b U : ℕ) := Box.join (price n b) (Compact.Graph.cost n b U)
theorem strongT [NeZero n] (ho : Weak.Interface o q (Calib.bits n b) U)
    (ha : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let Y := Occ.literal (Equiv.refl _) q U A true C ε
    ∃ y, (strong o).Runs (strongCost n b U) (source b A C ε) y ∧ produced (Calib.width n b) Y y := by
  intro Y
  obtain ⟨f,z,m,g,h⟩ := Compact.Graph.execute ho ha hc he
  exact ⟨_,(prepareT A hc he).seqT (Q:=engine o) ⟨_,Within.fromRun h,rfl,rfl⟩,f,z,m,g,rfl⟩
theorem strongFee (n b U : ℕ) : strongCost n b U = strongCost n b 0 + n^3*U := by
  unfold strongCost Box.join
  rw [Compact.Graph.tariff n b U]
  ring
end GraphRegularity.Gate.Trial.Partition
