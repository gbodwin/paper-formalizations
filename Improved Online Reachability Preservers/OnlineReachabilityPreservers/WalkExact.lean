import OnlineReachabilityPreservers.WalkRay

/-! Count exact budget pairs. The competitor with exactly P paths
certifies feasibility and the upper bound on retained mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Finset
open scoped Classical
variable {k s t : ℕ} {half : Bool} {x y : ℝ}

def Works (half : Bool) (k s N P : ℕ) : Prop :=
  ∃ v ≤ N, ∃ q ≤ P, ∃ out : Fin q → List (Fin v),
    Function.Injective out ∧ (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧
    localOrderAdmissible half k out ∧ listOutputAverageCaps out ∧
    (∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∑ i, (out i).length) ≤ ∑ i, (rows i).length) ∧
    (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other →
      (∑ i, (other i).length) ≤ loss s*(∑ i, (out i).length))

noncomputable def wins (half : Bool) (k s : ℕ) (x y : ℝ) (t : ℕ) :=
  (range t).filter fun i => Works half k s (ray x (i+1)) (ray y (i+1))

theorem Box.works {N P n p : ℕ} (a : Box half k s n p)
    (vn : 2*n ≤ N ∧ N ≤ 4*n) (qp : 2*p ≤ P ∧ P ≤ 4*p) :
    Works half k s N P := by
  obtain ⟨v,hv,q,hq,out,inj,ok,free,caps,r⟩ := a
  exact ⟨v,by omega,q,by omega,out,inj,ok,free,caps,r N P vn.1 vn.2 qp.1 qp.2⟩

theorem count (hx : 0 < x) (hy : 0 < y) :
    (hits half k s (reduce (ray x)) (reduce (ray y)) t).card ≤ (wins half k s x y t).card := by
  apply card_le_card
  intro i mem
  obtain ⟨h,good⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨h,Box.works good (room (big hx i)) (room (big hy i))⟩

end OnlineReachabilityPreservers.BudgetWalk
