import Regret18
import GraphRegularity.Appendix

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open Learn Appendix
variable {V : Type} [Fintype V]

structure Output (V : Type) where
  e : V → ℝ
  len : ℕ
  mask : Fin len → Cut V
  coef : Fin len → ℝ

def Output.F (D : Output V) : Mat V :=
  fun p => ∑ i, if inside (D.mask i) p then D.coef i else 0

def Output.R (D : Output V) (A : Mat V) := A - full D.e D.F

omit [Fintype V] in
theorem Output.identity (D : Output V) (A : Mat V) : A = full D.e D.F + D.R A :=
  (add_sub_cancel _ _).symm

def Output.Bounded (D : Output V) (u : ℝ) :=
  ∀ i, |D.coef i| * vol D.e (D.mask i).1 * vol D.e (D.mask i).2 ≤ u

def norm₁ (A : Mat V) := ∑ p, |A p|

def single (p : V × V) : Cut V := (fun i => decide (i = p.1),fun i => decide (i = p.2))
def index (V : Type) [Fintype V] := (Fintype.equivFin (V × V)).symm
def exactList (A : Mat V) : Output V :=
  ⟨fun _ => 1,Fintype.card (V × V),fun i => single (index V i),fun i => A (index V i)⟩

theorem exact_F (A : Mat V) : (exactList A).F = A := by
  funext p
  change (∑ i, if inside (single (index V i)) p then A (index V i) else 0) = _
  rw [Equiv.sum_comp (index V) (fun y => if inside (single y) p then A y else 0)]
  simp [inside,single,← Prod.ext_iff]

theorem exact_R (A : Mat V) : (exactList A).R A = 0 := by
  rw [Output.R,exact_F]
  funext p
  simp [full,exactList]

theorem exact_mass (A : Mat V) : (exactList A).Bounded (norm₁ A) := by
  intro i
  have h := single_le_sum (s := univ) (f := fun p => |A p|)
    (fun p _ => abs_nonneg _) (mem_univ (index V i))
  simpa [exactList,vol,single,norm₁] using h

def weights (z : V → ℝ) := z + unif V

theorem weights_pos [Nonempty V] {z : V → ℝ} (hz : Prob z) (i : V) : 0 < weights z i := by
  exact add_pos_of_nonneg_of_pos (hz.1 i) (by unfold unif; positivity)

theorem weights_mass [Nonempty V] {z : V → ℝ} (hz : Prob z) : mass (weights z) = 2 := by
  rw [weights,mass,Pi.add_def,sum_add_distrib]
  change mass z + mass (unif V) = _
  rw [hz.2,unif_prob.2]; norm_num

def trial (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (z : V → ℝ) (r : ℕ) : Output V :=
  ⟨weights z,r,fun i => Oracle.chosen A (weights z) τ Q i.val,
   fun i => Oracle.coeff A (weights z) τ Q i.val⟩

variable {z : V → ℝ} (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V)

theorem trial_F [Nonempty V] (hz : Prob z) (r : ℕ) :
    (trial A τ Q z r).F = Oracle.decode (weights z) (Oracle.walk A (weights z) τ Q r) :=
  funext fun p => (Oracle.short A _ τ Q (weights_pos hz) r p).symm

theorem trial_R [Nonempty V] (hz : Prob z) (r : ℕ) :
    (trial A τ Q z r).R A = A - Oracle.raw (weights z) (Oracle.walk A (weights z) τ Q r) := by
  rw [Output.R,trial_F _ _ _ hz,Oracle.restore (weights_pos hz)]
  rfl

theorem trial_step [Nonempty V] (hz : Prob z) (r : ℕ) :
    let R := (trial A τ Q z r).R A
    let b := rect R (Q R)
    let c := if |b| ≤ 2*τ then 0 else (if 0 ≤ b then τ else -τ)/4
    Oracle.chosen A (weights z) τ Q r = Q R ∧
    Oracle.coeff A (weights z) τ Q r = c := by
  dsimp only
  rw [trial_R _ _ _ hz]
  refine ⟨rfl,?_⟩
  unfold Oracle.coeff Oracle.factor
  rw [weights_mass hz,show (2:ℝ)^2 = 4 by norm_num]
  rfl

theorem trial_mass [Nonempty V] (hz : Prob z) (r : ℕ) (ht : 0 < τ) :
    (trial A τ Q z r).Bounded τ := by
  have hm := weights_mass hz
  have vb (S : V → Bool) : 0 ≤ vol (weights z) S ∧ vol (weights z) S ≤ mass (weights z) := by
    constructor
    · apply sum_nonneg
      intro i _
      split <;> simp [(weights_pos hz i).le]
    · apply sum_le_sum
      intro i _
      split <;> simp [(weights_pos hz i).le]
  intro i
  let c := (trial A τ Q z r).coef i
  let C := (trial A τ Q z r).mask i
  rw [mul_assoc]
  refine le_trans (b := |c| * mass (weights z)^2) ?_
    (Oracle.term_bound A _ τ Q (by rw [hm]; norm_num) ht i.val)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (vb C.1).2 (vb C.2).2 (vb C.2).1
    (by rw [hm]; norm_num)) (abs_nonneg _)

end GraphRegularity.Algorithmic
