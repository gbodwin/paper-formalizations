import Directed.RouteBudget
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

variable (G a b)

def trimCost : List V → Finset V → ℕ
  | [],_ => 0
  | i::l,S => Cost.comparisons G (S.erase i) (fun _ => 0) b +
    trimCost l (if Emit.reach G a b (S.erase i) then S.erase i else S)

theorem trim_bound (l : List V) (S : Finset V) :
    trimCost G a b l S ≤ l.length*(Fintype.card V)^3 := by
  induction l generalizing S with
  | nil => simp [trimCost]
  | cons i l ih =>
    rw [trimCost,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (Cost.comparisons_le ..)

def pathCost : ℕ → (V × V → ℚ) → ℚ → ℕ
  | 0,_,_ => 0
  | k+1,f,R =>
    if 0 < R then
      let l := pick G a b f
      let S := links b l
      let t := cut f S R
      Cost.comparisons (support G a f) ((univ.erase a).erase b) (fun _ => 1) b +
        trimCost G a b l l.toFinset + pathCost k (debit f S t) (R-t)
    else 0

theorem path_bound (k : ℕ) (f : V × V → ℚ) (r : ℚ) :
    let n := Fintype.card V
    pathCost G a b k f r ≤ k*((n+1)*n^3) := by
  intro n
  induction k generalizing f r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pathCost]
    split
    · have z : (pick G a b f).length ≤ n := by
        unfold pick
        cases eq : Program.best (support G a f) ((univ.erase a).erase b) (fun _ => (1:ℚ)) a b with
        | none => exact Nat.zero_le _
        | some l => exact Cost.span eq
      rw [Nat.succ_mul,add_comm]
      apply Nat.add_le_add (ih _ _)
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add ((trim_bound ..).trans (Nat.mul_le_mul_right _ z)) (Cost.comparisons_le ..)
    exact Nat.zero_le _
end Directed.Routes
