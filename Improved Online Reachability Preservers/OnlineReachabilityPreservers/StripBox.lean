import OnlineReachabilityPreservers.BudgetBox
import OnlineReachabilityPreservers.NarrowBudgetClean
import OnlineReachabilityPreservers.ProfileAxis

/-! At half cutoffs six through eight, growth in the path budget
alone suffices. All successful boxes can use the same loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Strip
open Finset
open scoped Classical
variable {k n p b : ℕ}

def price (k : ℕ) := NarrowBudget.loss k 1 + 145*RowBand.loss k (145*145)
def loss (k : ℕ) := 16*(18*price k)

def Box (k n p : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    Function.Injective out ∧ (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧
    localOrderAdmissible true k out ∧ listOutputAverageCaps out ∧
    ∀ N P : ℕ, 2*n ≤ N → N ≤ 4*n → 2*p ≤ P → P ≤ 4*p →
      (∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible true k rows ∧
        (∑ i, (out i).length) ≤ ∑ i, (rows i).length) ∧
      (∀ other : Fin P → List (Fin N), (∀ i, (other i).Nodup) →
        localOrderAdmissible true k other →
        (∑ i, (other i).length) ≤ loss k*(∑ i, (out i).length))

theorem box {M C : ℕ} (lo : 6 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (room : 16*p ≤ n^2) (cost : C ≤ price k)
    (d : n ≤ M) (h : p ≤ M) (top : Profile.Bound true k n p M)
    (good : RowBand.Clean n p k M C) : Box k n p := by
  obtain ⟨v,hv,q,hq,out,inj,ne,sim,free,low,_,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half:=true) (k:=k)
      (by omega) hn hp d h (by omega) (retention:=C) good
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
  exact le.trans (Nat.mul_le_mul_left 16 (low.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 18 cost))))

theorem narrow (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 0 < n) (hp : 0 < p)
    (room : 16*p ≤ n^2) (small : p^3 ≤ n^2) : Box k n p := by
  obtain ⟨rows,nd,ok,top,d,h⟩ := localOrderExtremal_isDense n p k true hn hp
  exact box lo hn hp room (Nat.le_add_right _ _) d h top
    (NarrowBudget.indexed lo hi (by decide : 0<1) (by simpa using small)
      hn hp rows nd ok (hn.trans_le d))

theorem slow (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 0 < n) (hp : 0 < p)
    (room : 16*p ≤ n^2) (fit : p ≤ 2*b) (fail : ¬ Box k n p)
    {B : ℕ} (prev : Profile.Bound true k n b B) (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (legal : localOrderAdmissible true k paths) :
    144*(∑ i, (paths i).length) ≤ 145*B := by
  obtain ⟨rows,nd,ok,top,d,h⟩ := localOrderExtremal_isDense n p k true hn hp
  have low := top paths ss legal
  rcases Profile.rows_or_clean rows nd ok (hn.trans_le d) lo hi 145 with good|⟨R,sub,rare,big⟩
  · exact (fail (box lo hn hp room (Nat.le_add_left _ _) d h top good)).elim
  obtain ⟨other,sim,free,mass⟩ := Profile.reserve rows nd ok R sub rare big
    (by decide) le_rfl (by omega : p ≤ 145*b)
  have cut := prev other sim free
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [mass,Nat.mul_le_mul_left n low,Nat.mul_le_mul_left n cut]

end OnlineReachabilityPreservers.Strip
