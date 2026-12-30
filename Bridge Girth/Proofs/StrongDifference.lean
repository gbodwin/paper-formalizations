import StrongClean
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop Hop.Reverse.Four

/-- In the original labels 2301, 12, 03 the distinct-label test holds
even for the unordered notion. -/
theorem unorderedFour (k : Nat) : Free jumps All k := by
  intro r m v e _ w
  have a := w.river
  have b := w.step 0 w.pos
  have c := w.diff 0 w.pos
  have p := w.pos
  have last := w.step (m-1) (by omega)
  rw [show m-1+1=m by omega] at last
  have t := w.diff (m-1) (by omega)
  change jumps (e 0) (v 0) (v 1) at b
  unfold jumps at a b last
  by_cases one : m=1
  · subst m; rcases a with a|a|a <;> omega
  have dif := w.paths 0 (m-1) (by omega) (by omega)
  rcases a with a|a|a <;> omega

theorem localFailure : ¬ Blocked jumps (· < ·) 2 := by
  intro h
  have a : Prior jumps (· < ·) 2 0 1 :=
    .step (q:=0) .same (by decide) (by simp [jumps])
  have b : Prior jumps (· < ·) 2 0 2 :=
    .step (q:=1) a (by decide) (by simp [jumps])
  exact h (x:=0) (y:=3) (by simp [jumps])
    (.step (q:=0) b (by decide) (by simp [jumps]))

theorem strictDifference :
    Data jumps points (List.range 3) (List.range 4) ∧
    (∀ k, Free jumps All k) ∧ (∀ k, Free jumps (· < ·) k) ∧
    ¬ TaggedFreeAt jumps (· < ·) 2 :=
  ⟨data,unorderedFour,free,fun h =>
    localFailure ((taggedIff data.sys.orders Thick.natStrict).mp h)⟩
end Bridge.Clean.Strong
