import ReachabilityPreservers.ShortMatrix
namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short
variable {V : Type*} [LinearOrder V] [Fintype V]

def ceiling (T : Tree V) (Q : Graph V) :=
  size T * Fintype.card V ^ 2 + (3*scale T Q + (Q.card+1))

omit [LinearOrder V] [Fintype V] in
theorem cost_cells (s : List (Row V)) :
    (s.flatMap terms).length = cells s := by
  simp [List.length_flatMap,terms,cells,add_comm]

omit [LinearOrder V] [Fintype V] in
theorem one_row {s : List (Row V)} {r : Row V} (m : r ∈ s)
    {f : Term V → ℤ} (u : ∀ t, (f t).natAbs ≤ 1) :
    (coeff r f).natAbs ≤ cells s := by
  have e : 1+r.rhs.length ≤ cells s := by
    induction s with
    | nil => simp at m
    | cons a l h =>
      change 1+r.rhs.length ≤ 1+a.rhs.length + cells l
      rcases List.mem_cons.mp m with rfl|w
      · omega
      · exact (h w).trans (Nat.le_add_left _ _)
  unfold coeff
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg]
  have := many r.rhs f u
  have := u r.lhs
  omega

theorem dimensions (T : Tree V) (Q : Graph V) :
    Fintype.card (Column T Q) ≤ ceiling T Q ∧
    Fintype.card (Index T Q) ≤ ceiling T Q ∧ (matrix T Q).fits (ceiling T Q) := by
  obtain ⟨n,l,_⟩ := counts T Q
  have w := fee_size T []
  have a : cells (rows T Q) ≤ ceiling T Q := l.trans (Nat.le_add_left _ _)
  refine ⟨?_,?_,?_,fun j i => ?_,fun j => ?_,fun i => ?_⟩
  · rw [Fintype.card_coe]
    unfold supportSet
    apply (List.toFinset_card_le _).trans
    rw [List.length_append,cost_cells]
    exact Nat.add_le_add w l
  · rw [Fintype.card_fin]
    unfold ceiling;omega
  · unfold ceiling;omega
  · exact (one_row ((rows T Q).get_mem j) (fun t => unit_entry t i.val)).trans a
  · exact (one_row ((rows T Q).get_mem j) unit_constant).trans a
  · exact (many _ _ (fun t => unit_entry t i.val)).trans (w.trans (Nat.le_add_right _ _))

end ReachabilityPreservers.MDGC.Sparse

namespace ReachabilityPreservers.Short.LP
def poly (P : ℕ) := (2*((P+P+(P+P)+1+1)*P)+2)*(P+P+1+1)
def inputBits (n m B : ℕ) := (n*m+n+m)*(bits B+1)
def outputBits (n m B : ℕ) := (n+n+(m+m)+1+1)*(budget n m B+1)

theorem lengths {n m P : ℕ} (a : n ≤ P) (b : m ≤ P) :
    budget n m P ≤ poly P ∧ inputBits n m P ≤ (P*P+P+P)*(P+2) ∧
    outputBits n m P ≤ (P+P+(P+P)+1+1)*(poly P+1) := by
  have c : n+n+(m+m)+1+1 ≤ P+P+(P+P)+1+1 := by omega
  have k : budget n m P ≤ poly P := by
    apply Nat.mul_le_mul _ (by omega : m+n+1+1 ≤ P+P+1+1)
    unfold bits
    have := Nat.log_le_self 2 (2*((n+n+(m+m)+1+1)*P)+1)
    have := Nat.mul_le_mul_right P c
    omega
  refine ⟨k,Nat.mul_le_mul ?_ ?_,Nat.mul_le_mul c (Nat.succ_le_succ k)⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul a b) a) b
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.log_le_self _ _))
end ReachabilityPreservers.Short.LP
