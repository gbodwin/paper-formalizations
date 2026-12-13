import OnlineReachabilityPreservers.WideBudgetHalf
import OnlineReachabilityPreservers.SummitFull
import OnlineReachabilityPreservers.DetourFrozen

/-! The starting-average version of the full-input cleaning argument of
Lemma 39. This is relative to the full input mass, without a hypothesis
comparing half and full maxima. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

/-- Use the shorter cycle bound inside a full family. There is one
extra step of full exclusion available in the final splitting argument. -/
theorem full_fourth (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (high : 160000*(h-1)*n^3*p^2 ≤ (∑ i, (rows i).length)^4) :
    Clean false n p (h+5) (∑ i, (rows i).length) := by
  have tall : n ≤ ∑ i, (rows i).length := by
    have := Nat.mul_le_mul_left (11*n) (show 1 ≤ h+6 by omega)
    omega
  by_cases low : (∑ i, (rows i).length) ≤ 8*p
  · obtain ⟨v,hv,q,hq,out,nd,good,le,ub,caps⟩ :=
      regularization_list_frozen_low_mass rows ss ok.halfFree (by omega) hn hp tall long (by omega)
    exact ⟨v,hv,q,hq,out,nd,good,by omega,ub,caps⟩
  obtain ⟨kept,sub,share,safe⟩ := Detour.Interior.purge rows ss large
    (fun _ le => ok.halfFree (le.trans (by omega))) hn hp dense (by omega) high
  exact Detour.frozen rows kept ss (by omega) ok hn hp tall long sub share safe

def lengthFactor (h : ℕ) := 100*(2*h+5)
def cycleFactor (h : ℕ) := 160000*(h-1)

/-- Here k = h+5. The last alternative only matters for short paths. -/
def FullRange (n p h : ℕ) :=
  lengthFactor h*n ≤ p ∧ 15000000000^4*n^4 ≤ p^3 ∧
    ((lengthFactor h)^20*p^5 ≤ n^8 ∨ cycleFactor h*n^3 ≤ p^2 ∨
      (lengthFactor h)^20*(cycleFactor h)^3*n ≤ p)

theorem full (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (room : FullRange n p h)
    (long : p ≤ ∑ i, (rows i).length) :
    Clean false n p (h+5) (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  have mass : 100*n*(2*h+5) ≤ M := by
    rw [mul_right_comm]
    exact room.1.trans long
  have tall := Nat.mul_le_mul_left (100*n) (show 1 ≤ 2*h+5 by omega)
  have box (fit : LiftedPowerRange n p M) : Clean false n p (h+5) M :=
    of_box rows ss ok.halfFree (by omega) hn hp (by change n ≤ M; omega) long fit
  by_cases wide : lengthFactor h*p ≤ M
  · rcases fifth (M := M) room.2.1 with fit | vol
    · exact box fit
    have many : 100*p*(2*h+1) ≤ M := by
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 100 (by omega : 2*h+1 ≤ 2*h+5))).trans wide
    obtain ⟨v,hv,q,hq,out,nd,good,le,ub,caps⟩ :=
      Detour.Summit.regularization_list_frozen_full_dense_uniform rows ss large ok hn hp mass many vol
    exact ⟨v,hv,q,hq,out,nd,good,by omega,ub,caps⟩
  have fourthCase (high : cycleFactor h*n^3*p^2 ≤ M^4) : Clean false n p (h+5) M := by
    have dense : 11*n*(h+6) ≤ M := by
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right n (by unfold lengthFactor; omega :
        11*(h+6) ≤ lengthFactor h)).trans (room.1.trans long)
    exact full_fourth rows ss ok large hn hp dense long high
  rcases room.2.2 with easy | high | scale
  · apply box
    refine ⟨3,by decide,?_⟩
    change M^20 ≤ 2^20*n^8*p^15
    calc
      _ ≤ (lengthFactor h*p)^20 := Nat.pow_le_pow_left (le_of_not_ge wide) _
      _ = 1*((lengthFactor h)^20*p^5)*p^15 := by ring
      _ ≤ 2^20*n^8*p^15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) easy)
  · apply fourthCase
    calc
      _ ≤ p^2*p^2 := Nat.mul_le_mul_right _ high
      _ = p^4 := by ring
      _ ≤ M^4 := Nat.pow_le_pow_left long _
  exact (short hp scale long (le_of_not_ge wide)).elim box fourthCase

end OnlineReachabilityPreservers.WideBudget
