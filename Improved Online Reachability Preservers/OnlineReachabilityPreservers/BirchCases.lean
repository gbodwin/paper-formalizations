import OnlineReachabilityPreservers.BirchFrozen
import OnlineReachabilityPreservers.BirchRates
import OnlineReachabilityPreservers.HalfFiveProjection
import OnlineReachabilityPreservers.FullContiguousWalkNormalForms

/-! Counting tests at half cutoff six and full cutoff eight after standard splitting. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p k r d : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem upper {U : Finset (I × V)} :
    ∑ e ∈ supports rows half k U, e.card ≤ 2*k*(supports rows half k U).card := by
  classical
  calc
    _ ≤ ∑ _e ∈ supports rows half k U, 2*k := sum_le_sum fun e m => by
      obtain ⟨_,d,le,b,_,rfl⟩ := mem_filter.mp m
      rw [size]
      omega
    _ = _ := by simp [mul_comm]

theorem half_safe (ss : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    : localOrderAdmissible true 5 (pieces paths) :=
  listRegularizedPaths_halfFree_five_of_unique ss
    (fun _ h => free (by omega)) (fun {i j x y} => @unique i j x y) _ _

theorem full_safe (ss : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 8)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    : localOrderAdmissible false 6 (pieces paths) := by
  have six : BridgeFree (Before paths) 6 := fun _ h => free (by omega)
  exact listRegularizedPaths_fullFree_of_no_short_otherRowWalk paths ss
    (noShortOtherRowWalk_of_fullFree_unique_le_six paths unique six le_rfl) _ _

theorem half_six
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (cost : 3*(defects paths true 6).card ≤ 25*(∑ i, (paths i).length)) :
    Budget paths true 6 := by
  refine of_total (d := 120) ss hn hp dense long (half_safe ss free unique) ?_ twelve
  have le : ∑ e ∈ defects paths true 6, e.card ≤ 2*6*(defects paths true 6).card := upper
  omega

theorem full_eight
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : BridgeFree (Before paths) 8)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (cost : ∑ e ∈ defects paths false 8, e.card ≤ 275*(∑ i, (paths i).length)) :
    Budget paths false 8 := by
  refine of_total (d := 330) ss hn hp dense long (full_safe ss free unique) ?_ fourteen
  omega

theorem full_eight_after_seven
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (safe : BridgeFree (Before (pieces paths)) 7)
    (cost : 6*(defects paths false 8).card ≤ 275*(∑ i, (paths i).length)) :
    Budget paths false 8 := by
  refine of_total (r := 7) (d := 880) ss hn hp dense long safe ?_ sixteen
  have le : ∑ e ∈ defects paths false 8, e.card ≤ 2*8*(defects paths false 8).card := upper
  omega

end OnlineReachabilityPreservers.Birch
