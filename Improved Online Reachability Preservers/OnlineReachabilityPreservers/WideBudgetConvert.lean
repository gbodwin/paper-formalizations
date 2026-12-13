import OnlineReachabilityPreservers.WideBudgetMaximum
import OnlineReachabilityPreservers.RowBandCleaning
import OnlineReachabilityPreservers.CascadeLattice

/-! A family satisfying the starting-average caps is already weakly uniform
on both sides. Reapply density-block cleaning to obtain output-average caps
without paying a logarithm or lowering the half-bridge cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
variable {n p k M : ℕ}

private theorem comparable {x y d : ℕ}
    (hi : (x:ℝ) ≤ 4*(M:ℝ)/d) (lo : (M:ℝ)/(4*(d:ℝ)) ≤ y) :
    x ≤ 64*y := by
  have bound : (x:ℝ) ≤ 64*(y:ℝ) := calc
    _ ≤ 4*(M:ℝ)/d := hi
    _ = 16*((M:ℝ)/(4*(d:ℝ))) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ 16*(y:ℝ) := mul_le_mul_of_nonneg_left lo (by norm_num)
    _ ≤ 64*(y:ℝ) := by gcongr; norm_num
  exact_mod_cast bound

private theorem uniform {E A : Type*} [DecidableEq A] (T : Finset E) (f : E → A)
    (compare : ∀ i j, projectionFiberCard T f i ≤ 64*projectionFiberCard T f j) :
    ProjectionWeakUniform T f 64 := by
  intro i
  have count : T.card = ∑ j ∈ T.image f, projectionFiberCard T f j :=
    card_eq_sum_card_fiberwise (f := f) (fun _ h => mem_image_of_mem f h)
  calc
    _ = ∑ _j ∈ T.image f, projectionFiberCard T f i := by simp
    _ ≤ ∑ j ∈ T.image f, 64*projectionFiberCard T f j :=
      sum_le_sum fun j _ => compare i j
    _ = 64*T.card := by rw [← mul_sum,← count]

theorem Clean.output (c : Clean true n p k M) (positive : 0 < M) :
    RowBand.Clean n p k M (294*25600) := by
  obtain ⟨v,hv,q,hq,out,nd,ok,lower,upper,caps⟩ := c
  let S := pieceIncidences out univ
  have pos : 0 < ∑ i, (out i).length := by omega
  have count : S.card = ∑ i, (out i).length := pieceIncidences_card nd univ
  have hit : S.Nonempty := card_pos.mp (count.symm ▸ pos)
  have fr : ProjectionWeakUniform S Prod.fst 64 := by
    apply uniform
    intro i j
    unfold S
    rw [projectionFiberCard_row,projectionFiberCard_row,
      List.toFinset_card_of_nodup (nd i),List.toFinset_card_of_nodup (nd j)]
    exact comparable (caps.2 i).2 (caps.2 j).1
  have fv : ProjectionWeakUniform S Prod.snd 64 := by
    apply uniform
    intro i j
    unfold S
    rw [projectionFiberCard_vertex,projectionFiberCard_vertex]
    exact comparable (caps.1 i).2 (caps.1 j).1
  obtain ⟨a,ha,b,hb,rows,ss,free,lo,hi,bounds⟩ :=
    regularization_list_output_average_of_density_block (k:=k) true out nd ok pos S
      (Subset.refl _) hit fr fv (by decide : 0<1)
      (by rw [one_mul,count]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.fst)))
      (by rw [one_mul,count]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.snd)))
  exact ⟨a,ha.trans hv,b,hb.trans hq,rows,ss,free,by omega,hi.trans upper,bounds⟩

end OnlineReachabilityPreservers.WideBudget
