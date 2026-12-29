import PublicGoods.MatrixPrice
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n : ℕ}

def flux (S : Finset (Fin n)) (w : MatrixQ n) (i j : Fin n) : ℚ :=
  w i j - if j = i then ∑ k ∈ S, w k i else 0

def flowRow (S : Finset (Fin n)) (w : MatrixQ n) (x : QV n) (i : Fin n) : Row n :=
  ⟨∑ j ∈ S, flux S w i j * x j, fun j => if j ∈ S then -flux S w i j else 0⟩

def ceilingRow (x : QV n) (i : Fin n) : Row n :=
  ⟨x i, fun j => if j = i then -1 else 0⟩
def lockRow (w : MatrixQ n) (x : QV n) (i : Fin n) : Row n :=
  ⟨if w i i = 0 then -x i else 0,fun j => if j = i then 1 else 0⟩

def residualRows (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) :=
  ids.map (ceilingRow x) ++ ids.map (lockRow w x) ++ ids.map (flowRow ids.toFinset w x)

theorem residual_length (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) :
    (residualRows ids w x).length = 3*ids.length := by
  simp only [residualRows,List.length_append,List.length_map]
  omega

theorem flux_sum (S : Finset (Fin n)) (w : MatrixQ n) (v : RV n) (i : S) :
    ∑ j ∈ S, (flux S w i j : ℝ) * v j = price S w (flow i (restrict S v)) := by
  rw [price_flow]
  simp only [flux,Rat.cast_sub,apply_ite (fun a : ℚ => (a:ℝ)),Rat.cast_sum,Rat.cast_zero,sub_mul,
    Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',i.prop,ite_true,restrict]
  simp only [← Finset.sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl) (fun j => v j * (w i j : ℝ)),
    ← Finset.sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl) (fun j => (w j i : ℝ))]
  simp only [mul_comm]

theorem flow_eval (S : Finset (Fin n)) (w : MatrixQ n) (x : QV n) (y : RV n) (i : S) :
    (flowRow S w x i).eval y = price S w (flow i (restrict S (liftQ x) - restrict S y)) := by
  change _ = price S w (flow i (restrict S (liftQ x - y)))
  rw [← flux_sum]
  simp only [Row.eval,flowRow,Rat.cast_sum,Rat.cast_mul,apply_ite,Rat.cast_neg,
    Rat.cast_zero,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,neg_mul,Finset.sum_neg_distrib,Pi.sub_apply,liftQ,mul_sub,
    Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

theorem ceiling_eval (x : QV n) (y : RV n) (i : Fin n) :
    (ceilingRow x i).eval y = liftQ x i - y i := by
  simp [Row.eval,ceilingRow,apply_ite,ite_mul,liftQ,sub_eq_add_neg]

theorem lock_eval (w : MatrixQ n) (x : QV n) (y : RV n) (i : Fin n) :
    (lockRow w x i).eval y = (if w i i = 0 then -liftQ x i else 0) + y i := by
  simp [Row.eval,lockRow,apply_ite,ite_mul,liftQ]

end PublicGoods.Exact
