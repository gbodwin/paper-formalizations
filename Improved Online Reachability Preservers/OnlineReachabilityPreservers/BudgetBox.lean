import OnlineReachabilityPreservers.JointFrequency
import OnlineReachabilityPreservers.LiteralCompletion
import OnlineReachabilityPreservers.FrozenSmallBudgets

/-! A single clean family for two entire doubled budget intervals.
Both maxima are tested at every pair, including the path-heavy side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetGrid
open Finset
variable {n p k b c M B : ℕ} {half : Bool}

def loss := 16*(18*Joint.loss 2 288)

/-- The exact-size competitor ensures nonvacuity and gives the upper
bound on the retained mass even for the distinct-path interpretation. -/
def Box (half : Bool) (k n p : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    Function.Injective out ∧ (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧
    localOrderAdmissible half k out ∧ listOutputAverageCaps out ∧
    ∀ N P : ℕ, 2*n ≤ N → N ≤ 4*n → 2*p ≤ P → P ≤ 4*p →
      (∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
        (∑ i, (out i).length) ≤ ∑ i, (rows i).length) ∧
      (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
        localOrderAdmissible half k other →
        (∑ i, (other i).length) ≤ loss*(∑ i, (out i).length))

theorem spare (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths) (two : 2 ≤ k) (hp : 0 < p)
    (dense : 8*p ≤ ∑ i, (paths i).length) : 16*p ≤ n^2 := by
  have h : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
    cases half
    · exact BridgeFree.halfFree ok
    · exact ok
  let H := ∑ i, (paths i).length
  have moment : H^2 ≤ p*(2*(n*n-n)+H) := listMass_square_le_halfTwo paths ss h two
  have cut : 8*H ≤ 2*(n*n-n)+H := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,mul_comm p 8]
    exact (Nat.mul_le_mul_right H dense).trans ((pow_two H).symm.le.trans moment)
  change 8*p ≤ H at dense
  rw [pow_two]
  omega

theorem box_of_growth (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (nx : n ≤ 2*b) (px : p ≤ 2*c)
    (bound : ∀ other : Fin c → List (Fin b), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths)
    (dense : 8*max n p ≤ ∑ i, (paths i).length)
    (gain : 145*B ≤ 72*∑ i, (paths i).length) : Box half k n p := by
  obtain ⟨best,nd,legal,top,d,h⟩ := localOrderExtremal_isDense n p k half hn hp
  have large := top paths ss ok
  have room := spare paths ss ok two hp (by omega)
  have good := Joint.growth (r:=288) best nd legal (by decide : 0 < 2) nx px bound
    (hn.trans_le d) (by omega)
  obtain ⟨v,hv,q,hq,out,inj,ne,sim,free,low,_,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half:=half) two hn hp d h
      (by omega) good
  have valid := fun i => And.intro (ne i) (sim i)
  refine ⟨v,hv,q,hq,out,inj,valid,free,caps,?_⟩
  intro N P nl nh pl ph
  have enough : P-q ≤ (N-v)^2/4 := by
    have := Nat.pow_le_pow_left (show n ≤ N-v by omega) 2
    omega
  obtain ⟨rows,dist,yes,allowed,above⟩ := literal_completion out inj valid free
    (show v ≤ N by omega) (show q ≤ P by omega) (by omega)
  refine ⟨⟨rows,dist,yes,allowed,by omega⟩,?_⟩
  intro other s a
  have le := scaled_rectangle_mass_bound (by decide : 0 < 4) (by decide : 0 < 4)
    top nh ph other s a
  unfold loss
  rw [mul_assoc]
  exact le.trans (Nat.mul_le_mul_left 16 low)

end OnlineReachabilityPreservers.BudgetGrid
