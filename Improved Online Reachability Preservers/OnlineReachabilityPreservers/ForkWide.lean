import OnlineReachabilityPreservers.ForkCount

/-! All intervening starts inherit the outward extensions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L S : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x y : Fin n}

theorem Locked.starts (step : Locked rows i x y) (ss : (rows i).Nodup)
    (far : (rows i).idxOf x + S ≤ (rows i).idxOf y) :
    ∃ f : Fin S ↪ Fin n, ∀ t, Locked rows i (f t) y := by
  obtain ⟨f,h⟩ := interval_embedding _ ss (far.trans (List.idxOf_le_length ..))
  refine ⟨f,fun t => ?_⟩
  by_cases eq : x = f t
  · exact eq ▸ step
  obtain ⟨mem,e⟩ := h t
  have ne := mt (List.idxOf_inj step.1.1).mp eq
  exact step.inward ⟨step.1.1,mem,by omega⟩ ⟨mem,step.1.2.1,by omega⟩

variable {D h : ℕ}

open scoped Classical in
noncomputable def farEnds (rows : Fin p → List (Fin n)) (S D L : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun t =>
    D < (wideRows rows L t.2).card ∧ ∃ x, Locked rows t.1 x t.2 ∧
      (rows t.1).idxOf x + S ≤ (rows t.1).idxOf t.2

theorem farEnds_count (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (one : Linear rows) (rich : Rich rows D)
    (S L : ℕ) : (farEnds rows S D L).card * S * D * L * D ≤ n*p := by
  classical
  apply count free one rich
  · intro t
    obtain ⟨x,h,far⟩ := (mem_filter.mp t.property).2.2
    exact h.starts (ss _) far
  intro t
  exact wide_next ss (mem_filter.mp t.property).2.1 _

end OnlineReachabilityPreservers.Detour.Fork
