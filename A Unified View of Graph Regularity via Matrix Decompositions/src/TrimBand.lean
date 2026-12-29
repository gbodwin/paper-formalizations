import GraphRegularity.Prune
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ}

/- Generalization of the original CP12 trim to arbitrary inputs of bounded degree. -/
theorem trim_degree {A : Mat (V k)} (bound : ∀ i, degree A i ≤ N k) (G : Graph (V k)) {e : ℝ} (hc : Close A G.adj e) :
    ∃ d : V k → ℝ, Bounded (full d G.edge) (2*N k) ∧ Close A (full d G.edge) (5*e) := by
  let B := G.adj
  let high (i : V k) := 2*N k < degree B i
  let d (i : V k) := if high i then 0 else G.node i
  let Y := full d G.edge
  let D : Mat (V k) := fun p => if high p.1 then B p else 0
  have hD : total D ≤ 2*e := by
    let C : Cut (V k) := (fun i => decide (high i),fun _ => true)
    have hh : rect (A-B) C = ∑ i, if high i then degree A i - degree B i else 0 := by
      rw [rect,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      by_cases hi : high i
      · simp [C,inside,hi,sum_sub_distrib,degree]
      · simp [C,inside,hi]
    have h : total D ≤ -2 * rect (A-B) C := by
      rw [hh,total,Fintype.sum_prod_type,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : high i
      · simp only [D,hi,ite_true]
        change degree B i ≤ _
        unfold high at hi
        linarith [bound i]
      · simp [D,hi]
    have hz : -e ≤ rect (A-B) C := (abs_le.mp (hc C)).1
    linarith only [h,hz]
  have eq (p : V k × V k) : Y p = if high p.1 ∨ high p.2 then 0 else B p := by
    by_cases hi : high p.1 <;> by_cases hj : high p.2 <;>
      simp [Y,full,d,hi,hj,B,Graph.adj]
  have hn (p) : 0 ≤ B p := G.adj_nonneg p
  have hs (p) : B (Prod.swap p) = B p := G.adj_symm p
  have hle (p) : Y p ≤ B p := by rw [eq]; split; exact hn _; exact le_rfl
  have hbd : Bounded Y (2*N k) := by
    refine ⟨fun p => ?_,fun p => ?_,fun i => ?_⟩
    · rw [eq]; split; exact le_rfl; exact hn _
    · simp only [eq,Prod.fst_swap,Prod.snd_swap,hs,or_comm]
    · by_cases hi : high i
      · simp [degree,eq,hi,(npos k).le]
      exact (sum_le_sum (s := univ) (fun j _ => hle (i,j))).trans (le_of_not_gt hi)
  have loss : total (B - Y) ≤ 4*e := by
    have h (p) : (B - Y) p ≤ D p + D p.swap := by
      by_cases hi : high p.1 <;> by_cases hj : high p.2 <;>
        simp [D,hi,hj,hs,eq,hn]
    apply (sum_le_sum (s := univ) (fun p _ => h p)).trans
    rw [sum_add_distrib,swap_total]
    change total D + total D ≤ _
    linarith
  refine ⟨d,hbd,fun C => ?_⟩
  have hr : |rect (B-Y) C| ≤ total (B-Y) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    have hp : 0 ≤ (B-Y) p := sub_nonneg.mpr (hle p)
    split
    · exact (abs_of_nonneg hp).le
    · simpa using hp
  have ht : rect (A-Y) C = rect (A-B) C + rect (B-Y) C := by
    simp only [rect_sub]; ring
  change |rect (A-Y) C| ≤ _
  rw [ht]
  exact (abs_add_le _ _).trans ((add_le_add (hc C) (hr.trans loss)).trans_eq (by ring))

end GraphRegularity.Cube
