import OnlineReachabilityPreservers.TailRoot
import OnlineReachabilityPreservers.TailAlternative

/-! A square root of a logarithm at six and one logarithm at seven
and eight. Both estimates use the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M R B : ℕ}

def capLoss (h B : ℕ) := if h = 2 then rootLoss B else RowBand.loss (h+4) B

def cost (h R : ℕ) :=
  max (2*threshold h) (max (max 2 (2*flatCost h) * RowBand.loss (h+4) 1)
    (2*capLoss h (2*(scale h*R))))

theorem cap_result (low : 2 ≤ h) (high : h ≤ 4) (positive : 0 < M)
    (short : Short n p (h+4) M 2 B) : Clean n p (h+4) M (2*capLoss h B) := by
  unfold capLoss
  split
  · subst h
    exact sqrt_clean short positive
  exact short.clean positive (by omega) (by omega)

theorem raise {k c d : ℕ} (good : Clean n p k M c) (le : c ≤ d) :
    Clean n p k M d := by
  obtain ⟨v,hv,q,hq,out,nd,ok,keep,under,caps⟩ := good
  exact ⟨v,hv,q,hq,out,nd,ok,keep.trans (Nat.mul_le_mul_right _ le),under,caps⟩

theorem linear (hn : 0 < n) (hp : 0 < p) (positive : 0 < M)
    (small : M ≤ 2*threshold h*max n p) : Clean n p (h+4) M (cost h R) := by
  obtain ⟨v,hv,q,hq,out,nd,ok,keep,under,caps⟩ :=
    Cascade.linear (k:=h+4) hn hp positive (Nat.pos_of_mul_pos_right (positive.trans_le small)) small
  exact ⟨v,hv,q,hq,out,nd,ok.halfFree,keep.trans (Nat.mul_le_mul_right _ (le_max_left ..)),under,caps⟩

theorem output (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (low : 2 ≤ h) (high : h ≤ 4)
    (positive : 0 < mass rows) (pr : 0 < R) (test : Fits n p (mass rows) R) :
    Clean n p (h+4) (mass rows) (cost h R) := by
  by_cases small : mass rows ≤ 2*threshold h*max n p
  · unfold mass at positive
    obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
    exact linear (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt) positive small
  have long : p ≤ mass rows := (le_max_right n p).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 2*threshold h by unfold threshold; omega)).trans
      (le_of_not_ge small))
  rcases alternative rows ss free low positive pr test (lt_of_not_ge small) with short|flat
  · exact raise (cap_result low high positive short) ((le_max_right ..).trans (le_max_right ..))
  exact raise (flat.clean long positive (by omega) (by omega)) ((le_max_left ..).trans (le_max_right ..))

end OnlineReachabilityPreservers.Tail
