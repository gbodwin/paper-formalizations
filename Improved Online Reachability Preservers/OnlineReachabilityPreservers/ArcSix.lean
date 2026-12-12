import OnlineReachabilityPreservers.ArcScale
import OnlineReachabilityPreservers.ArcSplit
import OnlineReachabilityPreservers.FrozenBlockTrimming
import OnlineReachabilityPreservers.ComponentSplitCleaning

/-! At half six the dense path split needs no structural assumptions.
The vertex split is a separate hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

theorem repair {V : Type*} [LinearOrder V] [Fintype V] (rows : Fin p → List V)
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (room : Fintype.card V ≤ 2*n)
    (mass : (∑ i, (rows i).length) = M) (dense : 300*n ≤ M) (long : 100*p ≤ M)
    (volume : 6400 * 200^3 * n^3 * p^2 ≤ M^4) :
    ∃ kept, (∀ i, List.Sublist (kept i) (splitListPaths rows (4*M/p) i)) ∧
      HalfBridgeFree (Before kept) 6 ∧ 93*M ≤ 100*(∑ i, (kept i).length) := by
  let D := M/(100*n)
  let L := M/(100*p)
  have small : 100*(far rows D L L).card ≤ M :=
    charge hn hp (by omega) long room volume (Arc.count ss free D L L)
  have fit : (∑ i, (rows i).length) ≤ p*(4*M/p) := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  obtain ⟨pieces,sub,legal,_,_,keep⟩ := Arc.split ss free (Nat.div_pos (by omega) hp) fit D L
  refine ⟨pieces,sub,legal,?_⟩
  have a : 100*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
  have b : 100*(Fintype.card V*(D+3)) ≤ 4*M := by
    apply (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right (D+3) room)).trans
    have one : 100*n*D ≤ M := Nat.mul_div_le ..
    rw [show 100*(2*n*(D+3)) = 2*(100*n*D)+600*n by ring]
    omega
  omega

theorem regularization_list_frozen_half_six_dense (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : 300*n ≤ ∑ i, (rows i).length) (long : 100*p ≤ ∑ i, (rows i).length)
    (volume : 6400 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : HalfBridgeFree (Before (splitListVertices rows (4*(∑ i, (rows i).length)/n))) 6) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let W := 4*M/n
  let copies := splitListVertices rows W
  apply regularization_list_frozen_after_quarter_width_deletions (half := true) (k := 6)
    rows ss hn hp (by omega) (by omega)
  obtain ⟨pos,bound,_⟩ := four_average_width hn (show n ≤ M by omega)
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  have room : Fintype.card (ListVertexBlockIndex rows W) ≤ 2*n := by
    change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
    change 3*(M/W) ≤ n at bound
    omega
  have mass : (∑ i, (copies i).length) = M :=
    sum_congr rfl fun i _ => splitListVertices_length rows W i
  obtain ⟨kept,sub,ok,paid⟩ := repair copies (fun i => splitListVertices_simple rows W i (ss i))
    safe hn hp room mass dense long volume
  exact ⟨kept,sub,ok,show 3*M ≤ 4*(∑ i, (kept i).length) by omega⟩

end OnlineReachabilityPreservers.Detour.Arc
