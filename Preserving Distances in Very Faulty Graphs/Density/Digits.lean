import Density.Loss
namespace VeryFaulty.Unit.Density.Scalar
open Finset Sum
variable {D q : ℕ}

def pack (q : ℕ) : (D : ℕ) → (Fin D → ℕ) → ℕ
  | 0, _ => 0
  | d+1, x => x 0 + q * pack q d (fun k => x k.succ)

/-- Evaluation distributes over the arithmetic of a track. -/
theorem pack_line (q i : ℕ) (x a : Fin D → ℕ) :
    pack q D (fun k => x k + i*a k) = pack q D x + i*pack q D a := by
  induction D with
  | zero => simp [pack]
  | succ d ih =>
    simp only [pack]
    rw [ih (fun k => x k.succ) (fun k => a k.succ)]
    ring

theorem digit {x y : ℕ} (hx : x < 2*q) (hy : y < 2*q)
    (color : (x < q) ↔ (y < q)) (same : x % q = y % q) : x = y := by
  by_cases small : x < q
  · rwa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (color.mp small)] at same
  have big := mt color.mpr small
  have aux (a : ℕ) (ha : ¬a < q) (hb : a < 2*q) : a % q = a-q := by
    calc
      _ = (q*1+(a-q))%q := by rw [show q*1+(a-q)=a by omega]
      _ = _ := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : a-q < q)]
  rw [aux x small hx,aux y big hy] at same
  omega

theorem pack_inj (x y : Fin D → ℕ) (hx : ∀ k, x k < 2*q) (hy : ∀ k, y k < 2*q)
    (c : ∀ k, x k < q ↔ y k < q) (e : pack q D x = pack q D y) : x = y := by
  induction D with
  | zero => funext k; exact Fin.elim0 k
  | succ d ih =>
    rw [pack,pack] at e
    have b := congrArg (fun n => n%q) e
    simp only [Nat.add_mul_mod_self_left] at b
    have head := digit (hx 0) (hy 0) (c 0) b
    rw [head] at e
    have pos : 0 < q := by have := hx 0; omega
    have t := ih (fun k => x k.succ) (fun k => y k.succ) (fun k => hx k.succ)
      (fun k => hy k.succ) (fun k => c k.succ) (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e))
    funext k
    exact Fin.cases head (fun j => congrFun t j) k

abbrev Axis (D : ℕ) := Fin D ⊕ Fin D
abbrev Dig (D : ℕ) := Axis D → ℕ
abbrev Color (D : ℕ) := Axis D → Bool
def color (q : ℕ) (x : Dig D) : Color D := fun k => decide (x k < q)
def code (q : ℕ) (x : Dig D) :=
  (pack q D (fun k => x (inl k)),pack q D (fun k => x (inr k)))

theorem recover_digits {x y : Dig D} (hx : ∀ k, x k < 2*q) (hy : ∀ k, y k < 2*q)
    (c : color q x = color q y) (e : code q x = code q y) : x = y := by
  have eq (k) : x k < q ↔ y k < q := by simpa [color] using congrFun c k
  have l := pack_inj (fun k => x (inl k)) (fun k => y (inl k))
    (fun k => hx _) (fun k => hy _) (fun k => eq _) (Prod.mk.inj e).1
  have r := pack_inj (fun k => x (inr k)) (fun k => y (inr k))
    (fun k => hx _) (fun k => hy _) (fun k => eq _) (Prod.mk.inj e).2
  funext k
  cases k with
  | inl k => exact congrFun l k
  | inr k => exact congrFun r k

def line (x a : Dig D) (i : ℕ) : Dig D := fun k => x k + i*a k

theorem noOverflow {h M : ℕ} (x a : Dig D)
    (hx : ∀ k, x k < (h+1)*M) (ha : ∀ k, a k ≤ M)
    {i : ℕ} (hi : i ≤ h) : ∀ k, line x a i k < 2*((h+1)*M) := by
  intro k
  have z : i*a k ≤ (h+1)*M := Nat.mul_le_mul (hi.trans (Nat.le_succ _)) (ha k)
  unfold line; have := hx k; omega

def vec (x : Dig D) : Vec (Axis D) := fun k => x k
theorem distance (x a : Dig D) (i : ℕ) :
    distSq (vec x) (vec (line x a i)) = (i : ℤ)^2*sq (vec a) := by
  unfold distSq sq
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [vec,line,Nat.cast_add,Nat.cast_mul]
  ring
end VeryFaulty.Unit.Density.Scalar
