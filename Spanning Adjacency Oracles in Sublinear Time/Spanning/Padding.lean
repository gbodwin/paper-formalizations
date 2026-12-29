import Spanning.BitDice

namespace Spanning.Random
open Finset
variable {A B : Type} [Fintype A] [Fintype B]

def average (f : A → ℚ) := (∑ x, f x) / Fintype.card A

theorem average_const [Nonempty A] (c : ℚ) : average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h

theorem average_congr (f g : A → ℚ) (h : ∀ x, f x = g x) :
    average f = average g := congrArg average (funext h)

theorem average_equiv (e : A ≃ B) (f : B → ℚ) :
    average (fun x => f (e x)) = average f := by
  rw [average,average, Fintype.card_congr e,Equiv.sum_comp e f]

theorem average_pair (f : A × B → ℚ) :
    average f = average fun a => average fun b => f (a,b) := by
  simp only [average,Fintype.card_prod,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,Nat.cast_mul]
  ring

variable {j b w : ℕ}
abbrev Rect (j w : ℕ) := Fin j → Block w

def trim (h : b ≤ w) (x : Rect j w) : Rect j b := fun i k => x i (Fin.castLE h k)
def plug (x : Rect j w) (y : Rect j b) : Rect j w :=
  fun i k => if a : k.val < b then y i ⟨k.val,a⟩ else x i k

def swapPrefix (h : b ≤ w) (p : Rect j w × Rect j b) := (plug p.1 p.2,trim h p.1)

theorem swapPrefix_inv (h : b ≤ w) :
    Function.Involutive (swapPrefix (j := j) h) := by
  rintro ⟨x,y⟩
  apply Prod.ext
  · funext i k
    simp only [swapPrefix,plug,trim]
    split <;> rfl
  · funext i k
    simp [swapPrefix,trim,plug]

theorem average_trim (h : b ≤ w) (f : Rect j b → ℚ) :
    average (fun x : Rect j w => f (trim h x)) = average f := by
  let e := (swapPrefix_inv (j := j) h).toPerm
  have a := average_equiv e (fun p => f p.2)
  rw [average_pair,average_pair (fun p : Rect j w × Rect j b => f p.2)] at a
  change average (fun x : Rect j w => average fun _ : Rect j b => f (trim h x)) =
    average (fun _ : Rect j w => average f) at a
  simpa only [average_const] using a

end Spanning.Random
