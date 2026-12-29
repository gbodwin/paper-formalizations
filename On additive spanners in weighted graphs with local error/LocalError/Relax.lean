import LocalError.PlusTwo

namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] {N : Network V} {H : Finset (Sym2 V)}
    {P : Finset (V × V)} {c c' : ℝ}

theorem Spans.relax (h : N.Spans P H c) (hcc : c ≤ c') : N.Spans P H c' := by
  refine ⟨h.1,fun z hz p hp => (h.2 z hz p hp).weaken ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcc (peak_bound _).1)

/-- The error and size assertions in Theorem 1.1 follow simultaneously
for all positive tolerances from the greedy +2 construction. -/
theorem theorem11Bounds [Fintype V] (N : Network V) (P : Finset (V × V)) :
    ∃ H, H.card^3 ≤ 16^3 * (Fintype.card V)^3 * P.card ∧
      ∀ ε : ℝ, 0 < ε → N.Spans P H (2+ε) := by
  obtain ⟨H,hH,hc⟩ := N.theorem13 P
  exact ⟨H,hc,fun _ h => hH.relax (le_add_of_nonneg_right h.le)⟩

end LocalError.Network
