import Hierarchy.StrictBalls
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {i j K : ℕ}

abbrev History (V : Type) := ℕ → Finset V

def pool (s : History V) (i : ℕ) : Finset V := if i=0 then univ else s i

def chain (p : ℕ → ℝ) : ℕ → (History V → ℝ) → ℝ
  | 0, f => f (fun _ => ∅)
  | i+1, f => chain p i (fun s =>
      avg (pool s i) (p i) (fun B => f (Function.update s (i+1) B)))

variable (p : ℕ → ℝ)

theorem stable (h : i ≤ j) (f : Finset V → Finset V → ℝ) :
    chain p (j+1) (fun s : History V => f (pool s i) (pool s (i+1))) =
    chain p i (fun s : History V => avg (pool s i) (p i) (f (pool s i))) := by
  induction j,h using Nat.le_induction with
  | base =>
    rw [chain]
    simp only [pool,Function.update_of_ne (show i ≠ i+1 by omega),Nat.succ_ne_zero,
      ↓reduceIte,Function.update_self]
  | succ j h ih =>
    rw [chain]
    simp only [pool, Function.update_of_ne (show i ≠ j+1+1 by omega),
      Function.update_of_ne (show i+1 ≠ j+1+1 by omega),const]
    exact ih

theorem observe (f : Finset V → ℝ) :
    chain p (i+1) (fun s : History V => f (pool s (i+1))) =
    chain p i (fun s : History V => avg (pool s i) (p i) f) :=
  stable p le_rfl (fun _ => f)

theorem linear (i : ℕ) (f g : History V → ℝ) :
    chain p i (fun s => f s + g s) = chain p i f + chain p i g := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    simp only [chain,add,ih]

theorem homogeneous (i : ℕ) (a : ℝ) (f : History V → ℝ) :
    chain p i (fun s => a * f s) = a * chain p i f := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => simp only [chain,scale,ih]

theorem constant (i : ℕ) (a : ℝ) : chain p i (fun _ : History V => a) = a := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [chain,const,ih]

theorem compare (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (i : ℕ) {f g : History V → ℝ}
    (h : ∀ s, f s ≤ g s) : chain p i f ≤ chain p i g := by
  induction i generalizing f g with
  | zero => exact h _
  | succ i ih =>
    rw [chain,chain]
    apply ih
    intro s
    exact mono (hp i).1 (hp i).2 fun _ _ => h _

theorem sum_chain (i k : ℕ) (f : ℕ → History V → ℝ) :
    chain p i (fun s => ∑ j ∈ range k, f j s) = ∑ j ∈ range k, chain p i (f j) := by
  induction k with
  | zero => simp [constant]
  | succ k ih =>
    simp only [sum_range_succ]
    rw [linear p i (fun s => ∑ j ∈ range k, f j s) (f k),ih]

def density (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => density p i * p i

theorem level_mean (i : ℕ) :
    chain p i (fun s : History V => ((pool s i).card:ℝ)) = Fintype.card V * density p i := by
  induction i with
  | zero => simp [chain,pool,density]
  | succ i ih =>
    rw [observe p (fun B : Finset V => (B.card:ℝ))]
    simp only [mean]
    simp_rw [mul_comm _ (p i)]
    rw [homogeneous p i (p i) (fun s : History V => ((pool s i).card:ℝ)),ih,density]
    ring

def factorial (A : Finset V) : ℝ := (A.card:ℝ)^2 - A.card

omit [Fintype V] in
theorem thin (A : Finset V) (q : ℝ) :
    avg A q factorial = q^2 * factorial A := by
  simp only [avg,factorial,mul_sub,sum_sub_distrib]
  change avg A q (fun B => (B.card:ℝ)^2) - avg A q (fun B => (B.card:ℝ)) = _
  rw [second,mean]
  ring

theorem moment (i : ℕ) :
    chain p i (fun s : History V => factorial (pool s i)) =
      density p i ^ 2 * factorial (univ : Finset V) := by
  induction i with
  | zero => simp [chain,pool,density]
  | succ i ih =>
    rw [observe p factorial]
    simp only [thin]
    rw [homogeneous p i _ (fun s : History V => factorial (pool s i)),ih,density]
    ring
end
end Hierarchy.Upper.Promote
