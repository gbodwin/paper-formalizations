import OnlineReachabilityPreservers.SpliceScale
import OnlineReachabilityPreservers.SpliceSplit
import OnlineReachabilityPreservers.FrozenBlockTrimming
import OnlineReachabilityPreservers.ComponentSplitCleaning

/-! At every half cutoff h+4 with h ≥ 2 the dense path split needs no structural assumptions.
The vertex split is a separate hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open Beacon (far)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem repair {V : Type*} [LinearOrder V] [Fintype V] (rows : Fin p → List V)
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (room : Fintype.card V ≤ 2*n)
    (mass : (∑ i, (rows i).length) ≤ M) (dense : 100*n*(h+1) ≤ M) (long : 100*p*h ≤ M)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ M^4) :
    ∃ kept, (∀ i, List.Sublist (kept i) (splitListPaths rows (4*M/p) i)) ∧
      HalfBridgeFree (Before kept) (h+4) ∧ Safe rows kept Sigma.fst h ∧
      100*(∑ i, (rows i).length) ≤ 100*(∑ i, (kept i).length)+8*M := by
  let D := M/(100*n)
  let L := M/(100*p)
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (100*p) (by omega : 0 < h)).trans long
  have small : 100*(far rows h D L L).card ≤ M :=
    charge (h := h) hn hp tall wide room volume (Beacon.count ss large free D L L)
  have fit : (∑ i, (rows i).length) ≤ p*(4*M/p) := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  obtain ⟨pieces,sub,legal,safe,_,_,keep⟩ := Splice.split ss large free (Nat.div_pos (by omega) hp) fit D L
  refine ⟨pieces,sub,legal,safe,?_⟩
  have a : 100*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
  have b : 100*(Fintype.card V*(D+h+1)) ≤ 4*M := by
    apply (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right (D+h+1) room)).trans
    have one : 100*n*D ≤ M := Nat.mul_div_le ..
    rw [show 100*(2*n*(D+h+1)) = 2*(100*n*D)+2*(100*n*(h+1)) by ring]
    omega
  rw [mul_assoc] at long
  rw [mul_add p L h] at keep
  omega

end OnlineReachabilityPreservers.Detour.Splice
