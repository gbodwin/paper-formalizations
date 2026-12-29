import CalibMachine
namespace GraphRegularity.Gate.Calib.Route
open Machine Addr Occ.Word
open Occ.Stack (encodePart)
variable {α : Type} {o : Weak.Port α} {n b U : ℕ} [NeZero n]
    {A : MatrixQ n} {C ε : ℚ} {q : OracleQ n}
def Represents (s : State α) (P : Occ.Part (Fin n)) : Prop :=
  match s with
  | .active _ (.done j _ _ best _) => j = n ∧ best = encodePart P
  | .trivial j _ _ _ a _ _ => j = n ∧ a = encodePart P
  | .singletons j _ _ _ _ _ => j = n ∧ P = Occ.discrete (Equiv.refl _)
  | _ => False

theorem literal (ho : Weak.Interface o q (bits n b) U) (h : WL.Sized b A)
    (hc : Cost.Bits b (C:ℝ)) (he : Cost.Bits b (ε:ℝ)) :
    let w := width n b
    let a := encodePart (Occ.first (Fin n))
    Represents ((Trace.advance (step o))^[budget n b U]
      (start α n a (record w 0) (memory w (input A C ε)) (tableE b ε) a))
      (Occ.literal (Equiv.refl _) q U A true C ε).partition := by
  intro w a
  rw [machine ho h hc he]
  change Represents _ (Occ.generate (Equiv.refl _) q U A true (η A C ε)
    (Depth.Schedule.rounds ε)).partition
  rw [← Depth.Schedule.cap_eq]
  unfold expected limit Occ.generate
  dsimp only
  rw [Fintype.card_fin]
  split
  · split
    · unfold Occ.setup
      rw [Fintype.card_fin]
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
end GraphRegularity.Gate.Calib.Route
