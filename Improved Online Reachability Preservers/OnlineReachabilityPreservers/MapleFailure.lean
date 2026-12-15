import OnlineReachabilityPreservers.MapleThreshold

/-! Failed cleaning forces packings in one rectangle after any deletion of at most M/60 incidences. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex
variable {n p k q d b C : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

def Persists (paths : Fin p → List (Fin n)) (half : Bool) (k q d : ℕ) : Prop :=
  let M := ∑ i, (paths i).length
  ∃ A B, (A : Finset _).card ≤ n ∧ (B : Finset _).card ≤ p ∧
    let R := cells (pieces paths) A B
    5*M ≤ 6*R.card ∧ ∀ Z, 60*(Z : Finset _).card ≤ M →
      let U := R \ Z
      49*M ≤ 60*U.card ∧ Rich (supports (pieces paths) half k U) U.card q d

theorem obstruction (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (enough : 61 ≤ 96*rate q d) (pos : 0 < d) (bad : ¬ Birch.Budget paths half k) :
    Persists paths half k q d := by
  obtain ⟨A,B,va,pb,large⟩ := trim paths ss hn hp dense long rfl
  let R := cells (pieces paths) A B
  refine ⟨A,B,va,pb,large,?_⟩
  intro Z hz
  have mass : 49*(∑ i, (paths i).length) ≤ 60*(R \ Z).card := by
    have le : R.card - Z.card ≤ (R \ Z).card := le_card_sdiff ..
    change 5*(∑ i, (paths i).length) ≤ 6*R.card at large
    omega
  refine ⟨mass,alternative mass enough pos ?_⟩
  rintro ⟨S,part,pay⟩
  exact bad ⟨A,B,va,pb,S,part.trans sdiff_subset,pay⟩

theorem necessary (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (enough : 61 ≤ 96*rate q d) (pos : 0 < d) (fail : ¬ Clean paths half k) :
    Persists paths half k q d :=
  obstruction ss hn hp dense long enough pos
    (fun h => fail (regularization_list_frozen_of_split_budget paths ss hn hp dense long h))

end OnlineReachabilityPreservers.Maple
