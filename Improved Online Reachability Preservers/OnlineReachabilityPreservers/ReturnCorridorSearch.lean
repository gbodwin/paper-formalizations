import OnlineReachabilityPreservers.ReturnCorridorGap
import OnlineReachabilityPreservers.RainbowListSearch

/-! A search certificate for two separated short routes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open SourceAudit
variable {V I : Type*} [DecidableEq I] [DecidableEq V]
local instance beforeDec (f : I → List V) (i : I) (x y : V) :
    Decidable (SourceAudit.BeforeIn f i x y) := by unfold SourceAudit.BeforeIn; infer_instance

theorem Route.search {rows : I → List V} {s t : V} {A : List I} {n : ℕ} {labels : List I}
    (r : Route rows s t A) (distinct : A.Nodup) (ok : ∀ j ∈ A, j ∈ labels)
    (le : A.length ≤ n) : rainbowSearch rows n labels s t = true := by
  induction r generalizing labels n with
  | nil x => cases n <;> simp [rainbowSearch]
  | @cons i x y z a step _ ih =>
    cases n with
    | zero => simp at le
    | succ k =>
      obtain ⟨off,nd⟩ := List.nodup_cons.mp distinct
      rw [rainbowSearch,Bool.or_eq_true]
      refine .inr (List.any_eq_true.mpr ⟨i,ok _ (by simp),List.any_eq_true.mpr
        ⟨y,step.2.1,?_⟩⟩)
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true step,ih nd ?_ (by simpa using le)⟩
      intro j hj
      exact List.mem_filter.mpr ⟨ok _ (List.mem_cons_of_mem _ hj),
        decide_eq_true fun eq => off (eq ▸ hj)⟩

end OnlineReachabilityPreservers.Detour
