import Spanning.PricePrep

namespace Spanning.Price
open Finset Prepare Shuffle Memory.CPU
variable {n D r C : ℕ}

/-- Allow sixteen operations per allocated integer slot for advancing
the rank counter, saving its answer and updating the destination pointer.
Twelve per vertex cover the color and row loops. -/
def coinPrice (n C r : ℕ) :=
  slots n C r * (effort (25*Nat.clog 2 n) (Shuffle.width n C)+16) + 12*n+5

def total (n C r : ℕ) := coinPrice n C r + limit n C r

noncomputable def run (I : Input n) (m : Mode) (dp : 0 < D) (C r : ℕ) (x : Coins n C r) :
    Memory.CPU.Task (Regular.Query n) :=
  let t := coinsRun I dp C r x
  let setup := t.steps+16*slots n C r+12*n+4
  match t.val with
  | none => ⟨none,setup⟩
  | some p =>
    let q := construction I m D C r p
    ⟨some q.val,setup+q.steps⟩

def Success (I : Input n) (m : Mode) (D C r : ℕ) (q : Memory.CPU.Task (Regular.Query n)) :=
  q.steps ≤ total n C r ∧
    ∃ H, Regular.Decodes m I q.val H ∧ quality I.graph m D C r H

open Classical in
noncomputable def loss (I : Input n) (m : Mode) (D C r : ℕ) (q : Memory.CPU.Task (Regular.Query n)) : ℚ :=
  if Success I m D C r q then 0 else 1

theorem price_loss (I : Input n) (m : Mode) (dp : 0 < D) (C r : ℕ) (x : Coins n C r) :
    loss I m D C r (run I m dp C r x) ≤ penalty I m D C r (coinsRun I dp C r x).val := by
  have a : (coinsRun I dp C r x).steps ≤
      slots n C r*effort (25*Nat.clog 2 n) (Shuffle.width n C)+1 :=
    (rank_steps x (lottery I dp (Color.samples n C r))).2
  rw [loss]
  cases e : (coinsRun I dp C r x).val with
  | none => rw [penalty]; split <;> norm_num
  | some p =>
    rw [penalty]
    by_cases ok : Shuffle.Good I m D C r p
    · have h := construction_success I m D C r p ok
      dsimp only at h
      have good : Success I m D C r (run I m dp C r x) := by
        rw [run]
        simp only [e,Success,total,coinPrice,Nat.mul_add]
        refine ⟨?_,Prepare.output I m D C r p,h.1,h.2.1⟩
        omega
      simp [good,ok]
    · rw [ite_eq_right ok]
      split <;> norm_num

theorem integer_runtime (I : Input n) (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*Color.deg I.graph v) (upper : ∀ v, Color.deg I.graph v ≤ C*D) :
    Random.average (fun x : Coins n C r => loss I m D C r (run I m dp C r x)) ≤
      1/((n^21:ℕ):ℚ) := by
  apply le_trans _ (charged_regular I m hn dp cp rp b lower upper).2
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => price_loss I m dp C r x)
    (Nat.cast_nonneg _)

end Spanning.Price
