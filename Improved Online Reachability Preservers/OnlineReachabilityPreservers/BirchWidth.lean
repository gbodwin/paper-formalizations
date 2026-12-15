import OnlineReachabilityPreservers.BirchTrim

/-! From a count on the whole split family to a rectangle paying for cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p k r d : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

abbrev pieces (paths : Fin p → List (Fin n)) :=
  let M := ∑ i, (paths i).length
  listRegularizedPaths paths (4*M/n) (4*M/p)

def Budget (paths : Fin p → List (Fin n)) (half : Bool) (k : ℕ) : Prop :=
  ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
    ∃ U ⊆ cells (pieces paths) A B, Pays (pieces paths) half k (∑ i, (paths i).length) U

noncomputable def defects (paths : Fin p → List (Fin n)) (half : Bool) (k : ℕ) :=
  supports (pieces paths) half k (cells (pieces paths) univ univ)

theorem mono (half : Bool) (k : ℕ) (A : Finset V) (B : Finset I)
    [Fintype I] [Fintype V] :
    supports rows half k (cells rows A B) ⊆ supports rows half k (cells rows univ univ) := by
  classical
  intro e m
  have small : cells rows A B ⊆ cells rows univ univ :=
    fun t mt => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp mt).2⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr ((inside m).trans small),(mem_filter.mp m).2⟩

theorem of_total
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (safe : localOrderAdmissible half r (pieces paths))
    (cost : 6*(∑ e ∈ defects paths half k, e.card) ≤ 5*d*(∑ i, (paths i).length))
    (enough : 61 ≤ 100*Larch.rate (2*r+1) d) : Budget paths half k := by
  obtain ⟨A,B,va,pb,large⟩ := trim paths ss hn hp dense long rfl
  refine ⟨A,B,va,pb,_,Subset.rfl,mean (d := d) safe large ?_ enough⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  let M := ∑ i, (paths i).length
  let U := cells (pieces paths) A B
  calc
    _ ≤ 6*(∑ e ∈ defects paths half k, e.card) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (mono half k A B))
    _ ≤ 5*d*M := cost
    _ = d*(5*M) := by ring
    _ ≤ d*(6*U.card) := Nat.mul_le_mul_left _ large
    _ = _ := by ring

end OnlineReachabilityPreservers.Birch
