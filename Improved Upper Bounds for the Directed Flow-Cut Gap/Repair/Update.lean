import Repair.Path
noncomputable section
namespace Directed.Price
open Finset
variable {n m R : ℕ} {u : I → ℝ} {f : I → ℕ}

def weights (n : ℕ) (i : I) : ℝ := if i=0 then 1/n else (1-1/(n:ℝ))/2

theorem sums (n : ℕ) : ∑ i, weights n i = 1 := by
  rw [show (univ : Finset I) = {0,1,2} by decide]
  norm_num [weights]

theorem size (hn : 4 ≤ n) (i : I) :
    0 < weights n i ∧ 1/(2*(n:ℝ)) ≤ weights n i ∧ weights n i ≤ 1 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have l : 0 < (n:ℝ) := by linarith
  unfold weights
  split <;> constructor
  all_goals try constructor
  all_goals (field_simp; linarith)

def price (u : I → ℝ) (f : I → ℕ) (i : I) := (1+1/u i)^(f i)
def addHit (f : I → ℕ) (X : Finset I) (i : I) := f i + if i ∈ X then 1 else 0

theorem increment (X : Finset I) (i : I) :
    price u (addHit f X) i =
      if i ∈ X then price u f i * (1+1/u i) else price u f i := by
  by_cases e : i ∈ X <;> simp [price,addHit,e,pow_succ]

inductive Schedule (hn : 4 ≤ n) : ℕ → (I → ℕ) → Prop where
  | start : Schedule hn 0 (fun _ => 0)
  | step {R f X : _} (prev : Schedule hn R f)
      (cut : X ∈ Edge.solve (path hn) (price (weights n) f) (weights n)) :
      Schedule hn (R+1) (addHit f X)

theorem exists_run (hn : 4 ≤ n) (R : ℕ) : ∃ f, Schedule hn R f := by
  induction R with
  | zero => exact ⟨_,.start⟩
  | succ k ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨X,c⟩ := Edge.solve_total (path hn) (price (weights n) x) (weights n)
    exact ⟨_,.step h c⟩

theorem allowed (hn : 4 ≤ n) {X}
    (cut : X ∈ Edge.solve (path hn) (price (weights n) f) (weights n)) :
    (∑ i ∈ X, price (weights n) f i) ≤ ∑ i, price (weights n) f i * weights n i := by
  obtain ⟨Y,h,s⟩ := gap_one (g:=path hn) (fun i => (size hn i).1.le) (sums n) (price (weights n) f)
  exact ((Edge.solve_spec.mp cut).2 _ h).trans s

theorem selected (hn : 4 ≤ n) (eq : n = 2^m) {i : I}
    (low : price (weights n) f i ≤ price (weights n) f 0) :
    f i ≤ (m+1)*f 0 := by
  have p := (size hn i).1
  have y : (2:ℝ) ≤ 1+1/weights n i := by linarith [(one_le_div p).mpr (size hn i).2.2]
  have z : 1+1/weights n 0 ≤ (2:ℝ)^(m+1) := by
    have t : (n:ℝ) = 2^m := by exact_mod_cast eq
    have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    simp [weights,pow_succ,← t]; linarith
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [pow_mul]
  exact ((pow_le_pow_left₀ (by norm_num) y _).trans low).trans
    (pow_le_pow_left₀ (by have := (size hn 0).1; positivity) z _)

theorem controls {hn : 4 ≤ n} (eq : n = 2^m) (run : Schedule hn R f) :
    (∑ i, f i) = R ∧ ∀ i, f i ≤ (m+1)*f 0 + 1 := by
  induction run with
  | start => simp
  | @step R f X _ cut ih =>
    have pos (i : I) : 0 < price (weights n) f i := by
      unfold price; have := (size hn i).1; positivity
    obtain ⟨i,rfl,lo⟩ := cheapest hn (fun j => (size hn j).1) (sums n) pos cut
    constructor
    · simp [addHit,sum_add_distrib,ih.1]
    intro j
    have a : f 0 ≤ addHit f {i} 0 := Nat.le_add_right ..
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left (m+1) a) 1)
    by_cases e : j=i
    · subst j; simpa [addHit] using selected hn eq (lo 0)
    simpa [addHit,e] using ih.2 j

/-- Every exact optimum, every tie choice, every horizon. -/
theorem obstruction {hn : 4 ≤ n} (eq : n = 2^m) (run : Schedule hn R f) :
    R ≤ (2*m+3)*f 0 + 2 := by
  obtain ⟨a,b⟩ := controls eq run
  rw [show (univ : Finset I) = {0,1,2} by decide] at a
  norm_num at a
  linarith [b 1,b 2]
end Directed.Price
