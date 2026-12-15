import OnlineReachabilityPreservers.MapleFailure

/-! It suffices to bound simultaneous packings on the entire split system. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex
variable {n p k q d b C : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem localize {V : Type*} [DecidableEq V] {F P : Finset (Finset V)}
    {tags : Finset V → Finset (Finset V)} (rule : Rules F tags q b C)
    (part : P ⊆ F) : Rules P tags q b C :=
  ⟨fun _ h => rule.size _ (part h), fun _ h => rule.part _ (part h),
    fun _ h => rule.cost _ (part h), rule.pos⟩

def Limited {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (M q d : ℕ) : Prop :=
  ∃ tags b C, Rules F tags q b C ∧ ∀ P ⊆ F, Fits tags P (96*d) C → 6*(P.card*b) ≤ 5*M*d

theorem certify (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (enough : 61 ≤ 96*rate q d) (pos : 0 < d)
    (test : Limited (defects paths half k) (∑ i, (paths i).length) q d) :
    Birch.Budget paths half k := by
  by_contra bad
  obtain ⟨A,B,va,pb,large,after⟩ := obstruction ss hn hp dense long enough pos bad
  obtain ⟨tags,b,C,rule,bound⟩ := test
  have rich := (after ∅ (by simp)).2
  simp only [sdiff_empty] at rich
  have sub : supports (pieces paths) half k (cells (pieces paths) A B) ⊆ defects paths half k :=
    Birch.mono half k A B
  obtain ⟨P,part,fit,high⟩ := rich tags b C (localize rule sub)
  have low := (bound P (part.trans sub) fit).trans (Nat.mul_le_mul_right d large)
  rw [mul_assoc 6 _ d,mul_comm _ d] at low
  exact high.not_ge (Nat.le_of_mul_le_mul_left low (by decide : 0 < 6))

theorem indexed (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (enough : 61 ≤ 96*rate q d) (pos : 0 < d)
    (test : Limited (defects paths half k) (∑ i, (paths i).length) q d) :
    Clean paths half k :=
  regularization_list_frozen_of_split_budget paths ss hn hp dense long
    (certify ss hn hp dense long enough pos test)

end OnlineReachabilityPreservers.Maple
