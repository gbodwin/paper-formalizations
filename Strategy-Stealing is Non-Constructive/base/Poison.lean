import Examples
namespace Steal.Chomp
open Steal.Order
variable {m n : Nat}
def eat (A : Hand (Square m n)) (x : Square m n) : Hand (Square m n) :=
  fun y => A y ∧ ¬ (y.1.val ≤ x.1.val ∧ y.2.val ≤ x.2.val)

inductive Literal : Hand (Square m n) → Bool → Prop
| win {A : Hand (Square m n)} {x : Square m n} :
    A x → x ≠ poison m n → Literal (eat A x) false → Literal A true
| lose {A : Hand (Square m n)} :
    A (poison m n) →
    (∀ x, A x → x ≠ poison m n → Literal (eat A x) true) → Literal A false

def restrict (A : Hand (Square m n)) : Hand (Safe m n) := fun x => A x.val
theorem poison_stays {A : Hand (Square m n)} (h : A (poison m n)) (x : Square m n)
    (safe : x ≠ poison m n) : eat A x (poison m n) := by
  refine ⟨h,?_⟩
  intro e
  apply safe
  simp only [poison,Fin.val_last] at e
  exact Prod.ext (Fin.ext (by simp [poison]; omega)) (Fin.ext (by simp [poison]; omega))

theorem restrict_cut (A : Hand (Square m n)) (x : Safe m n) :
    restrict (eat A x.val) = cut (bar m n) (restrict A) x := by
  funext y; simp [eat,restrict,cut,bar]

theorem erasePoison {A : Hand (Square m n)} {t : Bool}
    (h : Literal A t) : Result (bar m n) (restrict A) t := by
  induction h with
  | @win A x a ok _ ih =>
    refine Result.win (x := ⟨x,ok⟩) a ?_
    rw [← restrict_cut]; exact ih
  | lose _ _ ih =>
    apply Result.lose
    rintro ⟨x,hx⟩ a
    rw [← restrict_cut]
    exact ih x a hx

theorem restorePoison {B : Hand (Safe m n)} {t : Bool}
    (h : Result (bar m n) B t) :
    ∀ A : Hand (Square m n), A (poison m n) → B = restrict A → Literal A t := by
  induction h with
  | @win B x a _ ih =>
    rintro A h rfl
    exact .win (x := x.val) a x.property (ih _ (poison_stays h _ x.property)
      (restrict_cut A x).symm)
  | lose _ ih =>
    rintro A h rfl
    apply Literal.lose h
    intro x hx
    intro eq
    exact ih ⟨x,eq⟩ hx _ (poison_stays h _ eq) (restrict_cut A ⟨x,eq⟩).symm

theorem literal12 (m n : Nat) :
    Literal (m := m) (n := n) full true ↔ 0 < m + n :=
  Iff.trans ⟨erasePoison,fun h => restorePoison h full trivial rfl⟩ (theorem12 m n)
theorem literalCounterexample :
    Literal (m := 0) (n := 0) full false ∧ ¬ Literal (m := 0) (n := 0) full true :=
  ⟨restorePoison singleton full trivial rfl,fun h => Nat.lt_irrefl 0 ((literal12 0 0).mp h)⟩
end Steal.Chomp
