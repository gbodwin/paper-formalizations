import MLWAS.Layout
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}

variable {w q : ℕ}

theorem tuned_price (G : Graph V) (S : Finset V) (pos : 0 < q)
    (sq : Fintype.card V*w ≤ q*q) (l : Nonempty (Layout K w)) :
    price G S K ≤ (2+4*levels G)*q*K.card := by
  obtain ⟨u⟩ := l
  apply (component_price G S q _ (local_bound u G S pos)).trans
  have x : Fintype.card V * (marks u q).card ≤ q * (2*K.card) := by
    apply (Nat.mul_le_mul_left _ (few_marks u q)).trans
    rw [mul_comm (2*K.card/q),← mul_assoc]
    apply (Nat.mul_le_mul_right _ sq).trans
    rw [mul_assoc,mul_comm q (2*K.card/q)]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  convert Nat.add_le_add x (le_refl (4*levels G*(K.card*q))) using 1; ring

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

def blockSize (V : Type) [Fintype V] (w : ℕ) := Nat.sqrt (Fintype.card V*w)+1
def coeff (G : Graph V) := 4*(hubBits V + 1)*(2+4*levels G)

theorem layout_cost (nested : Antitone U) (ok : Feasible (network G U nested) L R)
    (l : ∀ i < L, Nonempty (Layout (R i) w)) :
    cost L (result G U L) ≤ coeff G * blockSize V w * cost L R := by
  apply (bound nested ok).trans
  unfold coeff cost
  rw [mul_assoc (4*(hubBits V+1)) _ (blockSize V w),mul_assoc (4*(hubBits V+1))]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun i h => tuned_price G (U i) (Nat.succ_pos _)
    (Nat.lt_succ_sqrt _).le (l i (mem_range.mp h))

theorem square_rate {s : ℕ} {A : ℝ} (le : s ≤ Fintype.card V) (pos : 0 ≤ A)
    (sw : (s:ℝ)*w ≤ A^2*Fintype.card V) :
    (blockSize V w:ℝ)*Real.sqrt s ≤ (1+A)*Fintype.card V := by
  let n := Fintype.card V
  have a : (Real.sqrt s) ≤ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    exact_mod_cast le.trans (show n ≤ n^2 by rw [sq]; exact Nat.le_mul_self _)
  have b : (Nat.sqrt (n*w):ℝ) ≤ Real.sqrt ((n:ℝ)*w) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le (n*w)
  have g : Real.sqrt ((n:ℝ)*w)*Real.sqrt s ≤ A*n := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    convert mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α:=ℝ) n) using 1 <;> unfold n <;> ring
  unfold blockSize
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,one_mul,add_comm]
  exact add_le_add a ((mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)).trans g)

theorem layout_rate (nested : Antitone U) (ok : Feasible (network G U nested) L R)
    (l : ∀ i < L, Nonempty (Layout (R i) w)) {A : ℝ} (pos : 0 ≤ A)
    (sw : ((U 0).card:ℝ)*w ≤ A^2*Fintype.card V) :
    (cost L (result G U L):ℝ)*Real.sqrt (U 0).card ≤
      coeff G * (1+A) * Fintype.card V * cost L R := by
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (layout_cost nested ok l)) (Real.sqrt_nonneg _)).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  have x := square_rate (card_le_univ (U 0)) pos sw
  convert mul_le_mul_of_nonneg_left x
    (show 0 ≤ (coeff G:ℝ)*cost L R by positivity) using 1 <;> ring

end
end MLWAS.Continuous.Cut

