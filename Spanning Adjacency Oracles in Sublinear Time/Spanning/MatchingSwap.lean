import Spanning.MatchTable
import Mathlib.Data.Fintype.Perm

namespace Spanning.Lower.Matching
open Finset
variable {V : Type} {s : ℕ} (M : Matching V s)

/-- Conjugating a matching by a permutation of ports. -/
def move (π : Equiv.Perm (PortPair V s)) : Matching V s where
  mate x := π (M.mate (π.symm x))
  inv x := by simp [M.inv]
  ne x := by
    intro e
    have h := congrArg π.symm e
    simp only [Equiv.symm_apply_apply] at h
    exact M.ne _ h

theorem move_back (π : Equiv.Perm (PortPair V s)) : (M.move π).move π.symm = M := by
  cases M
  simp [move]

theorem move_pair (π : Equiv.Perm (PortPair V s)) (x : PortPair V s) :
    (M.move π).mate (π x) = π (M.mate x) := by
  simp [move]

variable [DecidableEq V]

def swapReply (a b : PortPair V s) := M.move (Equiv.swap (M.mate a) b)

theorem swap_reply (a b : PortPair V s) (ab : a ≠ b) :
    (M.swapReply a b).mate a = b := by
  have e := M.move_pair (Equiv.swap (M.mate a) b) a
  rwa [Equiv.swap_apply_of_ne_of_ne (M.ne a) ab,Equiv.swap_apply_left] at e

theorem swap_back (a b : PortPair V s) (ab : a ≠ b) :
    (M.swapReply a b).swapReply a (M.mate a) = M := by
  rw [swapReply,M.swap_reply a b ab,Equiv.swap_comm]
  exact M.move_back (Equiv.swap (M.mate a) b)

theorem swap_agree (a b x : PortPair V s)
    (u : x ≠ M.mate a) (v : x ≠ b) (w : M.mate x ≠ M.mate a) (z : M.mate x ≠ b) :
    (M.swapReply a b).mate x = M.mate x := by
  have e := M.move_pair (Equiv.swap (M.mate a) b) x
  rwa [Equiv.swap_apply_of_ne_of_ne u v,Equiv.swap_apply_of_ne_of_ne w z] at e

end Spanning.Lower.Matching
