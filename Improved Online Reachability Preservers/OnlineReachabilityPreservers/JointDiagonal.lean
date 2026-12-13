import OnlineReachabilityPreservers.JointGrowth
import OnlineReachabilityPreservers.DiagonalBands

/-! A single doubling suffices to test the original budget triangles.
The test asks for growth by 145/72, or 145/144 after dividing out
the doubling. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
variable {n k : ℕ} {half : Bool}

theorem diagonal {a B : ℕ} (two : 2 ≤ k) (hn : 0 < n) (scale : n = 2*a)
    (bound : ∀ rows : Fin a → List (Fin a), (∀ i, (rows i).Nodup) →
      localOrderAdmissible half k rows → (∑ i, (rows i).length) ≤ B)
    (paths : Fin n → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths)
    (gain : 145*B ≤ 72*∑ i, (paths i).length) : DiagonalCleaningBand half k n := by
  obtain ⟨base,dist,valid,ok,top,dense⟩ := indexed_maximum_literal_of_le half two hn le_rfl
  have ss := fun i => (valid i).2
  have big := top paths simple legal
  obtain ⟨v,hv,q,hq,clean,inj,ne,simp',free,keep,under,caps⟩ :=
    growth_distinct (r:=288) base dist (fun i => (valid i).1) ss two ok hn hn dense
      (by decide : 0 < 2) scale.le scale.le bound (by omega)
  have fitLoss : loss 2 288 ≤ 25600*(4*(2*2^24)^2) := by decide
  have le := keep.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 fitLoss))
  refine ⟨v,hv,q,hq,clean,inj,fun i => ⟨ne i,simp' i⟩,free,caps,?_⟩
  intro N P lo fit hi
  obtain ⟨rows,d,r,l,m,_⟩ := indexed_maximum_literal_of_le half two (hn.trans_le lo) fit
  obtain ⟨bigger,sb,ab,total⟩ := exists_disjoint_copies_with_budgets (t := 1) base ss ok
    (by simpa using lo.trans fit : 1*n ≤ N) (by simpa using lo : 1*n ≤ P)
  rw [one_mul] at total
  refine ⟨⟨rows,d,r,l,under.trans (total.symm.trans_le (m bigger sb ab))⟩,?_⟩
  intro other s a
  rw [mul_assoc 4]
  exact (scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2) top
    hi (fit.trans hi) other s a).trans (Nat.mul_le_mul_left 4 le)

theorem step {X Y : ℕ} (h : 72*X ≤ 145*Y) : X^96 ≤ 2^97*Y^96 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 72^96)
  rw [← mul_pow,← mul_assoc]
  apply (Nat.pow_le_pow_left h 96).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

end OnlineReachabilityPreservers.Joint
