import PublicGoods.Batch
import PublicGoods.Least
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n : ℕ}
abbrev MatrixQ (n : ℕ) := Fin n → QV n
def atom (i j : Fin n) : MatrixQ n :=
  fun k l => if k = i ∧ l = j then 1 else 0

noncomputable def price (S : Finset (Fin n)) (w : MatrixQ n) : Price S :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => ∑ i : S, ∑ j : S, Y i j * (w i j : ℝ)
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_assoc,Finset.mul_sum]
  }

theorem price_apply (S : Finset (Fin n)) (w : MatrixQ n) (Y : Rows S) :
    price S w Y = ∑ i : S, ∑ j : S, Y i j * (w i j : ℝ) := rfl

theorem atom_apply (S : Finset (Fin n)) (i j : S) (Y : Rows S) :
    price S (atom i j) Y = Y i j := by
  simp [price_apply,atom,ite_and,apply_ite]

theorem price_entry (S : Finset (Fin n)) (w : MatrixQ n) (i j : S) :
    price S w (entry i j) = w i j := by simp [price_apply,entry,ite_and]

theorem price_diag (S : Finset (Fin n)) (w : MatrixQ n) (i : S) :
    price S w (diag i) = w i i := by simp [price_apply,diag,ite_and]

theorem price_flow (S : Finset (Fin n)) (w : MatrixQ n) (i : S) (v : Vec S) :
    price S w (flow i v) =
      ∑ j : S, v j * (w i j : ℝ) - v i * ∑ j : S, (w j i : ℝ) := by
  simp [price_apply,flow,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,ite_mul]

def blend (p q : ℚ) (w v : MatrixQ n) : MatrixQ n :=
  fun i j => (q * w i j + p * v i j) / (p+q)

theorem price_blend (S : Finset (Fin n)) (p q : ℚ) (w v : MatrixQ n) (Y : Rows S) :
    price S (blend p q w v) Y =
    ((q:ℝ) * price S w Y + (p:ℝ) * price S v Y) / ((p:ℝ)+q) := by
  simp only [price_apply,blend,Rat.cast_add,Rat.cast_div,Rat.cast_mul]
  simp only [div_eq_mul_inv,
    mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  simp only [mul_comm,mul_left_comm]

end PublicGoods.Exact
