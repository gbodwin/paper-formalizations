import Spanning.Protocol

/-! Safety on every branch, including inaccurate outcomes. -/
namespace Spanning.Random
open Sampling Sampling.Machine State
variable {A : Type} {P : A → Prop} {n : ℕ}

def Only (P : A → Prop) : Code A → Prop
| .stop none => True
| .stop (some y) => P y
| .ask _ _ f => ∀ i, Only P (f i)

theorem fixed_only {j w d : ℕ} (a : Seed j w d) {p : Code A} (ok : Only P p)
    {y : A} (eq : fixed a p = some y) : P y := by
  induction d generalizing p with
  | zero =>
    cases p with
    | stop x => rw [fixed] at eq; subst x; exact ok
    | ask => contradiction
  | succ d ih =>
    cases p with
    | stop x => rw [fixed] at eq; subst x; exact ok
    | ask m pos f =>
      rw [fixed] at eq
      obtain ⟨i,_,e⟩ := Option.bind_eq_some_iff.mp eq
      exact ih _ (ok i) e

theorem only_pick (m : ℕ) {f : ℕ → Code A} (ok : ∀ i, Only P (f i)) :
    Only P (pick m f) := by
  unfold pick
  split
  · exact ok
  · trivial

theorem only_run (I : Input n) (M : Machine n) (b L : ℕ)
    (next : Edge n → ℕ → Code A) (ok : ∀ e t, Only P (next e t))
    (t i : ℕ) : Only P (runAt I M b L next t i) := by
  induction t generalizing i with
  | zero => trivial
  | succ t ih =>
    rw [runAt]
    have restart : Only P (newBin M L (runAt I M b L next t)) :=
      only_pick _ fun _ => ih _
    unfold row
    apply only_pick
    intro z
    apply only_pick
    intro k
    dsimp only
    split
    · apply only_pick
      intro j
      apply only_pick
      intro u
      split
      · exact ok _ _
      · exact restart
    · exact ih _

theorem only_batch (I : Input n) (M : Machine n) (b L k : ℕ)
    (next : (Fin k → Edge n) → ℕ → Code A) (ok : ∀ w t, Only P (next w t))
    (t : ℕ) : Only P (batch I M b L k next t) := by
  induction k generalizing t with
  | zero => exact ok _ _
  | succ k ih =>
    rw [batch,draw,newBin]
    apply only_pick
    intro z
    apply only_run
    intro e u
    exact ih _ (fun _ _ => ok _ _) _

end Spanning.Random
