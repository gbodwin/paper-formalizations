import OnlineReachabilityPreservers.HazelLayers

/-! A collapsed middle step includes the triangle case in the four-layer calculation. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {q : ℕ} [Fact (Nat.Prime q)] {i j k l : Fin q} {r : ZMod q}
  {x y z w : ZMod q × ZMod q}

theorem no_chain (ns : ¬ IsSquare r) (ij : i < j) (jk : j ≤ k) (kl : k < l) (ne : x ≠ w) :
    shift r x (tick i) (tick j) + shift r y (tick j) (tick k) +
      shift r z (tick k) (tick l) ≠ shift r w (tick i) (tick l) := by
  intro e
  have ik := ij.trans_le jk
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (gap ij) (gap ik))
    (spaced ij jk kl)) (gap (ik.trans kl))) (positive ns ne))
    (displace (gap (jk.trans_lt kl)) e)

theorem tests (ns : ¬ IsSquare r) :
    Cedar.Tests (fun (x : ZMod q × ZMod q) (i : Fin q) => point r x (tick i)) := by
  constructor
  · intro x w i j ij ne e
    exact ne (separate (r := r) (gap ij) e)
  · intro x z w i j l ij jl _ _ ne e
    apply no_chain (y := x) (z := z) ns ij le_rfl jl ne
    rw [show shift r x (tick j) (tick j) = 0 by simp [shift],add_zero]
    exact e
  · intro x y z w i j k l ij jk kl _ _ _ ne
    exact no_chain ns ij jk.le kl ne


end OnlineReachabilityPreservers.Hazel
