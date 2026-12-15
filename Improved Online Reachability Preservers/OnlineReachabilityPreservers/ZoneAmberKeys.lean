import OnlineReachabilityPreservers.ZoneAmberChoice

/-! Three excluded rows suffice even when the competing last path was discarded. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
theorem keys (rows : Fin p → List (Fin n)) (q : Place n p) :
    ∃ E : Finset (Fin p), q.1 ∉ E ∧ E.card ≤ 3 ∧
      ∀ r : Corner rows, Here r q → r.k ∉ E → ∀ b, b ∉ E → Protect r b := by
  by_cases can : ∃ t : Corner rows, Here t q
  · obtain ⟨t,⟨ti,ty⟩,first⟩ := least _ can
    have ij : q.1 ≠ t.j := ti ▸ t.ij
    have ik : q.1 ≠ t.k := ti ▸ t.ik
    by_cases other : ∃ s : Corner rows, Here s q ∧ s.k ≠ t.k
    · obtain ⟨s,⟨⟨si,sy⟩,diff⟩,second⟩ := least _ other
      have sj : q.1 ≠ s.j := si ▸ s.ij
      refine ⟨{t.j,t.k,s.j},by simp [ij,ik,sj],?_,?_⟩
      · exact (card_insert_le ..).trans (Nat.succ_le_succ
          ((card_insert_le ..).trans (by simp)))
      intro r hr hk b hb d
      simp only [mem_insert,mem_singleton,not_or] at hk hb
      by_cases same : t.k = d
      · exact ⟨s,si.trans hr.1.symm,sy.trans hr.2.symm,second r ⟨hr,hk.2.1⟩,
          Ne.symm hb.2.2,same ▸ diff⟩
      exact ⟨t,ti.trans hr.1.symm,ty.trans hr.2.symm,first r hr,Ne.symm hb.1,same⟩
    refine ⟨{t.k},by simp [ik],by simp,?_⟩
    intro r hr hk
    exact (other ⟨r,hr,fun e => hk (mem_singleton.mpr e)⟩).elim
  exact ⟨∅,by simp,by simp,fun r hr => (can ⟨r,hr⟩).elim⟩

end OnlineReachabilityPreservers.Amber
