import Fidelity
namespace Steal.Order
variable {X : Type}

theorem reflect (P : Order X) (xs : List X) (c : Covers xs) (A : Hand X) (t : Bool) :
    Result (bottom P) (embed A) t ↔ Result P A t := by
  refine ⟨?_,transport⟩
  intro w
  rcases total xs c P A with a|a <;> cases t
  · exact False.elim (unique (transport a) w)
  · exact a
  · exact a
  · exact False.elim (unique w (transport a))

theorem allMoves (P : Order X) (xs : List X) (c : Covers xs) :
    (Move (bottom P) none ↔ Result P full false) ∧
    ∀ i, Move (bottom P) (some i) ↔ Move P i := by
  unfold Move
  rw [fresh,reflect P xs c]
  refine ⟨Iff.rfl,?_⟩
  intro i
  rw [old,reflect P xs c]
end Steal.Order

namespace Steal.Code
open Readback Tapes Storage

/-- One answer relation per stream. Costs and upper bounds use their
    respective tape and stack semantics. -/
theorem hardness15 (hex : Hex.HexTheorem) (reisch : Reisch22) :
    (Faithful SMMMove ∧ BitHard SMMMove ∧ smmBits) ∧
    (Faithful General.problem ∧ BitHard General.problem ∧ General.Upper) :=
  ⟨⟨smmFaithful,main15 hex reisch⟩,⟨generalFaithful,General.general15 hex reisch⟩⟩

theorem hardness18 (grier : Grier27) :
    Faithful MPMove ∧ BitHard MPMove ∧ mpBits :=
  ⟨mpFaithful,main18 grier⟩
end Steal.Code
