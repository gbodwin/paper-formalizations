import MixedSteiner
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Drift
variable {s N m : ℕ}

def circ (M x : ℕ) := min x (M-x)
def level (t : ℕ) : Expanded F J t V → ℕ
  | .inl (_,x) => circ F.modulus x.1.val
  | .inr (.inl (_,x,_)) => circ F.modulus x.1.val
  | .inr (.inr (e,_)) => circ F.modulus e.2.1.1.val
@[simp] theorem place (x : Site F J) (i : ℕ) (v : V) :
    level F J t (put F J t i x v)=circ F.modulus x.1.val := by
  unfold put; split <;> rfl

theorem move (x : Fin F.modulus) (a : Label F) (g : a.val.val ≤ s) :
    circ F.modulus (plus F x a).val ≤ circ F.modulus x.val+s ∧
    circ F.modulus x.val ≤ circ F.modulus (plus F x a).val+s := by
  have := a.val.isLt
  simp only [plus,circ]
  by_cases c : x.val+a.val.val < F.modulus
  · rw [Nat.mod_eq_of_lt c];omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem wireLevel (e : Bridge F J) {j : ℕ} (g : j<t) :
    level F J t (wire F J P t e j)=circ F.modulus e.2.1.1.val := by
  by_cases z : j=0
  · cases e with | mk i w =>
      rcases w with ⟨x,a|b⟩ <;> simp [wire,z,beginAt]
  simp only [wire,dite_eq_right z,dite_eq_left g];rfl

variable {E : V → V → Prop} (hs : ∀ a : Label F, a.val.val ≤ s)
include hs
theorem single {x y} (w : Step F J P E t x y) :
    level F J t y ≤ level F J t x+s ∧ level F J t x ≤ level F J t y+s := by
  cases w with
  | inner => simp
  | @piece e j hj =>
    rw [wireLevel F J P e hj]
    by_cases k : j+1<t
    · rw [wireLevel F J P e k];simp
    simp only [wire, Nat.succ_ne_zero, dite_eq_right k, ↓reduceDIte]
    rcases e with ⟨i,x,a|b⟩
    · simpa [endAt] using move F x.1 a (hs a)
    simp [endAt]

theorem slow {x y n} (w : Way (Unequal.edge F J P E t) x y n) :
    level F J t y ≤ level F J t x+n*s := by
  induction w with
  | nil => simp
  | arc e =>
    rw [one_mul]
    exact e.elim (fun a => (single F J P hs a).1) (fun a => (single F J P hs a).2)
  | join _ _ a b => rw [add_mul];omega
end Drift
end Tower
end
