import OnlineReachabilityPreservers.HazelTests

/-! Seven powers of paths and six of vertices, with no full bridge through four. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
theorem model (q : ℕ) (pq : q.Prime) (odd : 2 < q) :
    Cedar.Grid (q^6) (q^7) q (q^2) := by
  let : Fact (Nat.Prime q) := ⟨pq⟩
  obtain ⟨r,ns⟩ := available q odd
  have h := Cedar.grid (tests ns) odd.le
  have g : Fintype.card (Space (ZMod q)) = q^5 := by
    simp only [Space,Fintype.card_prod,ZMod.card]
    ring
  rw [g,Fintype.card_prod,ZMod.card,← sq,show q*q^5=q^6 by ring,show q^2*q^5=q^7 by ring] at h
  exact h

end OnlineReachabilityPreservers.Hazel
