import OnlineReachabilityPreservers.ElmTests

/-! Full-four paths ordered by a square half-box of layers. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
def side (q : ℕ) := (q+1)/2

theorem size (q : ℕ) : q ≤ 2*side q := by unfold side;omega

theorem model (q : ℕ) (pq : q.Prime) (odd : 2 < q) :
    Cedar.Grid (side q ^ 2 * q^5) (q^6) (side q ^ 2) q := by
  let : Fact (Nat.Prime q) := ⟨pq⟩
  obtain ⟨r,ns⟩ := Hazel.available q odd
  have fit : 2*(side q-1) < q := by unfold side;omega
  have lo : 2 ≤ side q := by unfold side;omega
  have h := Cedar.grid (tests ns fit) (by nlinarith : 2 ≤ side q * side q)
  have g : Fintype.card (Hazel.Space (ZMod q)) = q^5 := by
    simp only [Hazel.Space,Fintype.card_prod,ZMod.card]
    ring
  rw [g,ZMod.card,← sq,show q*q^5=q^6 by ring] at h
  exact h

end OnlineReachabilityPreservers.Elm
