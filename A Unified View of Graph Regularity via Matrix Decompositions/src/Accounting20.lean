import Cost19
import Pad18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibrated
variable {V : Type} [Fintype V]

def m (A : Mat V) := total A / 2

def euclid (A : Mat V) (d : V → ℝ) (s : ℕ) :=
  Real.sqrt (∑ i ∈ range s, phi (input A d) (atom d) i ^ 2)

def paper (A : Mat V) (s : ℕ) (C : ℝ) :=
  ∃ d, (∀ i, 0 < d i) ∧ euclid A d s ≤ C * m A / mass d

theorem prefix_iff [Nonempty V] (A : Mat V) (s : ℕ) (C : ℝ) :
    paper A s C ↔ ∃ d, Pseudo A d s (C * m A) := by
  unfold paper euclid Pseudo
  simp_rw [energy,Real.sqrt_sq (norm_nonneg _)]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  rw [le_div_iff₀ (Learn.positive_mass hd),mul_comm]

def units (A : Mat V) (lt : V → V → Prop) :=
  univ.filter (fun p : V × V => lt p.1 p.2 ∧ A p = 1)

theorem count_once (A : Mat V) (ha : Pad.Simple A) (lt : V → V → Prop)
    (orient : ∀ i j, i ≠ j → (lt i j ↔ ¬lt j i)) :
    m A = (units A lt).card := by
  let f (p : V × V) : ℝ := if lt p.1 p.2 ∧ A p = 1 then 1 else 0
  have h (p : V × V) : A p = f p + f p.swap := by
    rcases p with ⟨i,j⟩
    by_cases e : i = j
    · subst j
      simp [f,ha.1]
    have sym : A (j,i) = A (i,j) := ha.2.1 (i,j)
    rcases ha.2.2 (i,j) with a|a <;> by_cases g : lt j i <;>
      simp [f,sym,a,orient i j e,g]
  have hsum : ∑ p, f p = ((units A lt).card:ℝ) := by
    rw [units,← sum_boole]
  have hflip : ∑ p : V × V, f p.swap = ∑ p, f p := Equiv.sum_comp (Equiv.prodComm V V) f
  unfold m total
  rw [sum_congr rfl (fun p _ => h p),sum_add_distrib,hflip,hsum]
  ring

def budget (a q : ℕ) := (a*q)^2

theorem slope {a q : ℕ} {C K ε : ℝ}
    (ha : 2*C*(4*K+1) ≤ a) (he : 0 < ε) (hq : 1/ε ≤ q) {w : ℝ} (hw : 0 ≤ w) :
    2 * (C*w) * (4*K+1) ≤ Real.sqrt (budget a q) * (ε*w) := by
  have hq' := (div_le_iff₀ he).mp hq
  unfold budget
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  have H := mul_le_mul ha hq' zero_le_one (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right H hw]

end GraphRegularity.Calibrated
