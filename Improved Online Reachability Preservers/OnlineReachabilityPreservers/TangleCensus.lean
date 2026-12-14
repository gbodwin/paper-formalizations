import OnlineReachabilityPreservers.TangleStrip
import Mathlib.Data.Set.Finite.List

/-! Count every exceptional simple return once per closing comparison.
Only the steps of the return enter its denominator. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V]

noncomputable def returns (d : I → ℕ) (rows : I → List V) (k : ℕ) :=
  (univ ×ˢ (List.finite_length_le (Step I V) (k-3)).toFinset).filter
    (fun p : Step I V × List (Step I V) =>
      Before rows p.1.1 p.1.2.1 p.1.2.2 ∧ Walk rows p.1.2.2 p.1.2.1 p.2 ∧
      Forest p.2 ∧ ∃ e ∈ p.2, ¬ Similar d p.1.1 e.1)

variable {rows : I → List V} {d : I → ℕ} {k : ℕ}

theorem recorded {i : I} {a b : V} {es : List (Step I V)} :
    ((i,a,b),es) ∈ returns d rows k ↔ es.length ≤ k-3 ∧ Before rows i a b ∧
      Walk rows b a es ∧ Forest es ∧ ∃ e ∈ es, ¬ Similar d i e.1 := by
  simp only [returns,mem_filter,mem_product,mem_univ,true_and,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

theorem simple (t : returns d rows k) : Forest t.val.2 :=
  (mem_filter.mp t.property).2.2.2.1

theorem covers (d : I → ℕ) (rows : I → List V) (k : ℕ) :
    Cover rows k (Similar d) (fun t : returns d rows k => t.val.2)
      (fun t => t.val.1.1) (fun t => t.val.1.2.1) := by
  intro i a b es ab w h size
  by_cases good : ∀ e ∈ es, Similar d i e.1
  · exact .inl good
  push Not at good
  right
  refine ⟨⟨((i,a,b),es),recorded.mpr ⟨size,ab,w,h,good⟩⟩,fun _ m => m,?_⟩
  exact ⟨(i,a,b),List.mem_cons_self,rfl,.inl rfl⟩

end OnlineReachabilityPreservers.Tangle
