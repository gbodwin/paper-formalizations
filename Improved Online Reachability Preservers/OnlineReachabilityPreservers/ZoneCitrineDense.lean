import OnlineReachabilityPreservers.ZoneCitrineSplit
import OnlineReachabilityPreservers.ZoneCitrineScale

/-! The fifth-power bound for full inputs whose mean length is at least 128. Neither minimum average depends on the cutoff. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical

theorem dense (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (tall : 16384*n ≤ ∑ i, (rows i).length) (long : 128*p ≤ ∑ i, (rows i).length)
    (volume : 2^53*n^3*p^3 ≤ (∑ i, (rows i).length)^5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let D := M/(16384*n)
  let L := M/(128*p)
  let W := 4*M/p
  change 16384*n ≤ M at tall
  change 128*p ≤ M at long
  obtain ⟨family,sub,top,kept⟩ := core_exists ss free D L
  let E := bad family h L
  have small : 128*E.card ≤ M := charge hn hp tall long volume top
  have degree : 4096*(n*(D+3)) ≤ M := (scale hn tall).2
  have length : 128*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
  have nd (i) := (sub i).nodup (ss i)
  have allowed : BridgeFree (Before family) (h+5) :=
    localOrderAdmissible_of_sublist (half := false) (k := h+5) ss sub free
  have upper : (∑ i, (family i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have room : 3*M ≤ p*W := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [Nat.mul_add,Nat.mul_one] at t
    unfold W
    omega
  obtain ⟨pieces,simple,legal,width,cap,keep⟩ :=
    split (L := L) nd allowed large pos (upper.trans (by omega)) E
      (fun _ _ hit => mem_filter.mpr ⟨mem_univ _,hit⟩)
  apply Ledger.trim nd hn hp (by omega) (by omega) upper room pieces simple legal width (cap.trans upper)
  change 3969*M ≤ _ at kept
  change 9*M ≤ 10*∑ j, (pieces j).length
  omega

end OnlineReachabilityPreservers.Detour.Citrine
