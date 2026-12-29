import GreedyShortcuts.ChainCoverFlowPriceInput

/-! Feasibility, cost, and optimality for packed min-cost-flow requests.
Unique ordered endpoints identify the row amounts with an endpoint matrix. -/
namespace GreedyShortcuts.ChainCoverFlow.PriceInput

open Finset

namespace Request
variable {n : ℕ} (R : Request n)

abbrev Row := Fin R.arcs.length

def atRow (i : R.Row) : BoundedArc n := R.arcs[i.val]

def ends (i : R.Row) : Fin n × Fin n := ((R.atRow i).arc.tail,(R.atRow i).arc.head)

abbrev Amounts := R.Row → ℕ

def matrix (q : R.Amounts) (u v : Fin n) : ℕ :=
  ∑ i, if R.ends i = (u,v) then q i else 0

def capacity (u v : Fin n) : ℕ :=
  R.matrix (fun i => (R.atRow i).limit) u v

def RowsFeasible (q : R.Amounts) : Prop :=
  (∀ i, q i ≤ (R.atRow i).limit) ∧
  ∀ v, (∑ i, if (R.ends i).1 = v then (q i : ℤ) else 0) -
    (∑ i, if (R.ends i).2 = v then (q i : ℤ) else 0) = R.supply[v.val]

def RowsCost (q : R.Amounts) : ℤ := ∑ i, (q i : ℤ) * (R.atRow i).arc.cost

def RowsOptimum (q : R.Amounts) : Prop :=
  R.RowsFeasible q ∧ ∀ p : R.Amounts, R.RowsFeasible p → R.RowsCost q ≤ R.RowsCost p

def MatrixFeasible (f : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, f u v ≤ R.capacity u v) ∧
  ∀ v, (∑ w, (f v w : ℤ)) - (∑ w, (f w v : ℤ)) = R.supply[v.val]

def MatrixCost (f : Fin n → Fin n → ℕ) : ℤ :=
  R.RowsCost (fun i => f (R.ends i).1 (R.ends i).2)

def MatrixOptimum (f : Fin n → Fin n → ℕ) : Prop :=
  R.MatrixFeasible f ∧ ∀ g, R.MatrixFeasible g → R.MatrixCost f ≤ R.MatrixCost g

def serialize (q : R.Amounts) : List ℕ := List.ofFn q

def ReturnedOptimum (values : List ℕ) : Prop :=
  ∃ q : R.Amounts, values = R.serialize q ∧ R.RowsOptimum q

theorem ends_injective_of_nodup
    (h : (R.arcs.map (fun a => (a.arc.tail,a.arc.head))).Nodup) :
    Function.Injective R.ends := by
  intro i j he
  let l := R.arcs.map fun a => (a.arc.tail,a.arc.head)
  let a : Fin l.length := ⟨i.val,by simpa only [l,List.length_map] using i.isLt⟩
  let b : Fin l.length := ⟨j.val,by simpa only [l,List.length_map] using j.isLt⟩
  have hab : a = b := h.injective_get (by
    simpa only [l,a,b,List.get_eq_getElem,List.getElem_map,ends,atRow] using he)
  apply Fin.ext
  exact congrArg (fun t : Fin l.length => t.val) hab

theorem matrix_atRow (h : Function.Injective R.ends) (q : R.Amounts) (i : R.Row) :
    R.matrix q (R.ends i).1 (R.ends i).2 = q i := by
  classical
  unfold matrix
  rw [Prod.eta,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun he => hji (h he))
  · simp

theorem matrix_missing (q : R.Amounts) {u v : Fin n}
    (h : ¬ ∃ i, R.ends i = (u,v)) : R.matrix q u v = 0 := by
  unfold matrix
  exact Finset.sum_eq_zero (fun i _ => ite_eq_right (fun h' => h ⟨i,h'⟩))

theorem capacity_of_arc (h : Function.Injective R.ends) {a : BoundedArc n} (ha : a ∈ R.arcs) :
    R.capacity a.arc.tail a.arc.head = a.limit := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  have he : R.atRow i = a := hi
  have hcap := R.matrix_atRow h (fun i => (R.atRow i).limit) i
  unfold ends at hcap
  rw [he] at hcap
  exact hcap

theorem outgoing_matrix (q : R.Amounts) (v : Fin n) :
    (∑ w, (R.matrix q v w : ℤ)) = ∑ i, if (R.ends i).1 = v then (q i : ℤ) else 0 := by
  classical
  simp only [matrix,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rcases R.ends i with ⟨u,w⟩
  by_cases hv : u = v
  · subst u
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq,hv]

theorem incoming_matrix (q : R.Amounts) (v : Fin n) :
    (∑ w, (R.matrix q w v : ℤ)) = ∑ i, if (R.ends i).2 = v then (q i : ℤ) else 0 := by
  classical
  simp only [matrix,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rcases R.ends i with ⟨u,w⟩
  by_cases hv : w = v
  · subst w
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq,hv]

theorem matrixFeasible_of_rows {q : R.Amounts} (hq : R.RowsFeasible q) :
    R.MatrixFeasible (R.matrix q) := by
  refine ⟨?_,?_⟩
  · intro u v
    apply Finset.sum_le_sum
    intro i _
    split
    · exact hq.1 i
    · rfl
  · intro v
    rw [R.outgoing_matrix,R.incoming_matrix]
    exact hq.2 v

theorem matrix_restrict (h : Function.Injective R.ends)
    {f : Fin n → Fin n → ℕ} (hf : R.MatrixFeasible f) :
    R.matrix (fun i => f (R.ends i).1 (R.ends i).2) = f := by
  funext u v
  by_cases he : ∃ i, R.ends i = (u,v)
  · obtain ⟨i,hi⟩ := he
    simpa only [hi] using R.matrix_atRow h (fun j => f (R.ends j).1 (R.ends j).2) i
  · rw [R.matrix_missing _ he]
    have hcap := hf.1 u v
    unfold capacity at hcap
    rw [R.matrix_missing _ he] at hcap
    omega

theorem rowsFeasible_of_matrix (h : Function.Injective R.ends)
    {f : Fin n → Fin n → ℕ} (hf : R.MatrixFeasible f) :
    R.RowsFeasible (fun i => f (R.ends i).1 (R.ends i).2) := by
  refine ⟨?_,?_⟩
  · intro i
    have hcap := hf.1 (R.ends i).1 (R.ends i).2
    unfold capacity at hcap
    rwa [R.matrix_atRow h] at hcap
  · intro v
    let q : R.Amounts := fun i => f (R.ends i).1 (R.ends i).2
    change (∑ i, if (R.ends i).1 = v then (q i : ℤ) else 0) -
      (∑ i, if (R.ends i).2 = v then (q i : ℤ) else 0) = _
    rw [← R.outgoing_matrix q,← R.incoming_matrix q,R.matrix_restrict h hf]
    exact hf.2 v

theorem matrixCost_eq_rowsCost (h : Function.Injective R.ends) (q : R.Amounts) :
    R.MatrixCost (R.matrix q) = R.RowsCost q := by
  unfold MatrixCost RowsCost
  apply Finset.sum_congr rfl
  intro i _
  simp only [R.matrix_atRow h q]

theorem matrixOptimum_iff_rowsOptimum (h : Function.Injective R.ends) (q : R.Amounts) :
    R.MatrixOptimum (R.matrix q) ↔ R.RowsOptimum q := by
  constructor
  · intro hm
    refine ⟨?_,?_⟩
    · have hh := R.rowsFeasible_of_matrix h hm.1
      simpa only [R.matrix_atRow h q] using hh
    · intro q' hq'
      have hc := hm.2 (R.matrix q') (R.matrixFeasible_of_rows hq')
      rwa [R.matrixCost_eq_rowsCost h,R.matrixCost_eq_rowsCost h] at hc
  · intro hq
    refine ⟨R.matrixFeasible_of_rows hq.1,?_⟩
    intro f hf
    rw [R.matrixCost_eq_rowsCost h]
    exact hq.2 _ (R.rowsFeasible_of_matrix h hf)

theorem matrixCost_eq_sum (h : Function.Injective R.ends) (f : Fin n → Fin n → ℕ)
    (hf : R.MatrixFeasible f) (cost : Fin n → Fin n → ℤ)
    (hc : ∀ i : R.Row, (R.atRow i).arc.cost = cost (R.ends i).1 (R.ends i).2) :
    R.MatrixCost f = ∑ u, ∑ v, (f u v : ℤ) * cost u v := by
  let q : R.Amounts := fun i => f (R.ends i).1 (R.ends i).2
  have heq : R.matrix q = f := R.matrix_restrict h hf
  unfold MatrixCost RowsCost
  change ∑ i, (q i : ℤ) * (R.atRow i).arc.cost = _
  rw [← heq]
  simp only [matrix,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
  conv_rhs =>
    enter [2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  rcases R.ends i with ⟨r,s⟩
  simp only [Prod.mk.injEq]
  have hx (u : Fin n) :
      (∑ v, if r = u ∧ s = v then (q i : ℤ) * cost u v else 0) =
        if r = u then (q i : ℤ) * cost u s else 0 := by
    by_cases he : r = u <;> simp [he]
  simp only [hx,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Request

end GreedyShortcuts.ChainCoverFlow.PriceInput
