import WTExecute
open Finset
namespace GraphRegularity.WT
open Machine Cost TableRun
variable {V : Type} [Fintype V] {n : ℕ}
variable (e : Fin n ≃ V) (B : V × V → ℚ)

def flag (x : ℚ) : ℕ := if x.num = 0 then 0 else 1
def tally (f : V → ℕ) : ℕ := ((List.finRange n).map fun i => f (e i)).sum

theorem tally_eq (f : V → ℕ) : tally e f = ∑ v, f v := by
  rw [tally,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def meets (v : V) := decide (0 < tally e (fun u => flag (B (v,u))))

def guardPrice (n : ℕ) := 20*(n+1)*(n+1)
def route : Timed Bool :=
  let s := tally e (fun i => tally e (fun j => flag (B (i,j))))
  let d := tally e (fun i => flag (B (i,i)))
  (decide (0 < s) && decide (d+d ≤ s),guardPrice n)

variable {B} {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p) (bin : Loops.Binary A)
include ha bin

omit [Fintype V] in
theorem bit (p) : B p = 0 ∨ B p = 1 := by
  have g := bin.2 p
  rw [← ha] at g
  exact_mod_cast g

omit [Fintype V] in
theorem cast_flag (p) : (flag (B p):ℝ) = A p := by
  rw [← ha]
  rcases bit ha bin p with h|h <;> simp [h,flag]

theorem meets_eq : meets e B = marked B := by
  funext i
  rw [meets,tally_eq,marked]
  have eq (j) : flag (B (i,j)) = if B (i,j) = 1 then 1 else 0 := by
    rcases bit ha bin (i,j) with h|h <;> simp [h,flag]
  simp only [eq]

theorem route_ok : (route e B).1 ↔ Loops.useDP A := by
  have g : (↑(∑ i, ∑ j, flag (B (i,j))):ℝ) = ∑ p, A p := by
    simp only [Nat.cast_sum,cast_flag ha bin,Fintype.sum_prod_type]
  have h : (↑(∑ i, flag (B (i,i))):ℝ) = ∑ i, A (i,i) := by
    simp only [Nat.cast_sum,cast_flag ha bin]
  simp only [route,tally_eq,Bool.and_eq_true,decide_eq_true_eq,Loops.useDP,
    Loops.loops,Calibrated.m,GraphRegularity.total,← g,← h]
  rw [show ∀ x : ℝ, 0 < x/2 ↔ 0 < x from fun x => by constructor <;> intro <;> linarith,
    le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
  exact_mod_cast Iff.rfl

end GraphRegularity.WT
