import OnlineReachabilityPreservers.FountainMatching

/-! The input matching bound is strictly more general than the raw
block bound, even for large averages and arbitrary half exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem half_six_relay_budget_unbounded_with_small_matching (D H k : ℕ) (two : 2 ≤ k) :
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ paths : Fin p → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      HalfBridgeFree (Before paths) k ∧
      let M := ∑ i, (paths i).length
      (H+1)*max n p ≤ M ∧ D*M < Ravel.budget paths (M/p) ∧
      Ravel.load paths (M/p) ≤ 11*M ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        HalfBridgeFree (Before clean) k ∧ M ≤ 9*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let u := 24*(D+H+1)
  have large : 22 ≤ u := by unfold u; omega
  obtain ⟨m,pos,many,f,inj,well,ok,len,_,_,reg⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes (8*u) k (by omega)
  let M := ∑ i, (Fountain.family m f i).length
  have eq : M = 18*m+4 + m*(8*u) := by unfold M; rw [Fountain.total]; simp [len]
  have enough := Fountain.room (show 9*(D+1) ≤ u by unfold u; omega) many
  obtain ⟨density,lo,hi,L,lt⟩ :=
    Fountain.growth pos large enough (show 11*(H+1) ≤ 8*u by unfold u; omega) eq
  refine ⟨Fountain.size m m,Fountain.count m m,by unfold Fountain.size; omega,
    by unfold Fountain.count; omega,Fountain.family m f,Fountain.injective f m inj,
    Fountain.simple f well,Fountain.free f m well ok,density,lt.trans_le (Fountain.lower f m L),
    Fountain.light pos large lo f well len rfl,
    m,by unfold Fountain.size; omega,m,by unfold Fountain.count; omega,fun i => (f i).take u,?_⟩
  exact Fountain.witness pos large two lo hi f well ok len (reg u (by omega))

end OnlineReachabilityPreservers
