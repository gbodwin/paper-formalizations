import OnlineReachabilityPreservers.ForkClip
import OnlineReachabilityPreservers.ForkGuard

/-! Clean to linear intersections, reserve returns, then clip degrees. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows : Fin p → List (Fin n)}

theorem core (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (D : ℕ) :
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Sublist (rows i)) ∧
      BridgeFree (Before out) (h+5) ∧ Linear out ∧ Rich out D ∧ Protected out h ∧
      16*(∑ i, (rows i).length) ≤ 128*h*((∑ i, (out i).length)+n*(D+1)) := by
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) (h+5) :=
    localOrderAdmissible_of_sublist (half := false) (k := h+5) ss sub free
  have first := removeOppositeIntersections_mass ss free.halfFree (by omega)
  obtain ⟨mid,part,second,safe⟩ := protect nd ok (by omega)
  have simple (i) := (part i).nodup (nd i)
  obtain ⟨out,inside,third,rich⟩ := clip simple D
  have pre (i) := (inside i).trans (part i)
  have allsub (i) := (pre i).trans (sub i)
  refine ⟨out,allsub,localOrderAdmissible_of_sublist (half := false) (k := h+5) ss allsub free,
    ?_,rich,safe.sublist simple inside,?_⟩
  · intro i j x y diff xi xj yi yj
    exact removeOppositeIntersections_unique ss free.halfFree (by omega) diff
      ((pre i).subset xi) ((pre j).subset xj) ((pre i).subset yi) ((pre j).subset yj)
  have gain := first.trans (Nat.mul_le_mul_left 2 (second.trans (Nat.mul_le_mul_left _ third)))
  exact (Nat.mul_le_mul_left 16 gain).trans_eq (by ring)

theorem select {M A W D L : ℕ} (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h) (safe : Protected rows h)
    (mass : 16*M ≤ A*((∑ i, (rows i).length)+n*(D+1))) (pos : 0<W)
    (cost : A*n ≤ M) (tail : A*(p*L) ≤ M) (low : A*(n*D) ≤ M)
    (far : A*(farEnds rows W D L).card ≤ M) :
    ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧
      2*M ≤ A * ∑ i, (T i).card ∧ BridgeFree (Before (marked rows W T)) (h+5) := by
  obtain ⟨E,pay,near⟩ := loss rows W D L
  obtain ⟨T,on,par,size⟩ := pick_parity rows rows ss E W
  refine ⟨T,fun i x hx => List.mem_toFinset.mpr (on i x hx).1,?_,
    guard ss free large safe pos (fun i x y hy => near i x y (on i y hy).2) par⟩
  have left := Nat.mul_le_mul_left A pay
  have right := Nat.mul_le_mul_left A size
  rw [mul_add,mul_add] at left
  rw [mul_add,mul_left_comm A 2] at right
  rw [mul_add n D,mul_one,mul_add,mul_add] at mass
  omega

end OnlineReachabilityPreservers.Detour.Fork
