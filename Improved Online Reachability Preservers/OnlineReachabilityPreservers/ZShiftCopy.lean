import OnlineReachabilityPreservers.ZShiftRoute

/-! Transfer a quiet set through degree splitting, suppressing the
positions near the new cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Comparison RowBand FixedReturn
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k v C : ℕ} {rows : Family n p} {T : Fin p → Finset (Fin n)}

theorem copied (ss : ∀ i, (rows i).Nodup) (out : Family v p) (f : Fin v → Fin n)
    (sub : ∀ i, ((out i).map f).Sublist (rows i))
    (inside : ∀ i z, z ∈ out i → f z ∈ T i)
    (nd : ∀ i, (out i).Nodup) (free : HalfBridgeFree (Before out) k)
    (one : HalfCrossing.Unique out) (hp : 0 < p) (long : p ≤ M) (fit : v ≤ n)
    (cap : mass out ≤ M) (pay : M ≤ C * mass out)
    (deg : ∀ z, n * (occurrences (fun i => (out i).toFinset) z).card ≤ 4*M)
    (safe : Quiet rows (M/p/2+1) (k-4) T) :
    Clean n p k M (charge 4 (8*(C*2)^2)) := by
  classical
  let P i := protect (M/p) (out i)
  have pw := Nat.div_pos long hp
  have size : M ≤ C*2*∑ i, (P i).card := by
    rw [mul_assoc,Finset.mul_sum]
    exact pay.trans (Nat.mul_le_mul_left C (sum_le_sum fun i _ => protect_size pw (nd i)))
  have spread : Spread (fun i => (out i).toFinset) M 4 := by
    intro x
    refine le_trans (Nat.mul_le_mul_right _ ?_) (deg x)
    exact (card_le_univ _).trans (by simpa)
  have incl (i) : P i ⊆ (out i).toFinset := filter_subset ..
  obtain ⟨a,ha,q,hq,w,s,l,lo,hi,caps⟩ :=
    sample nd free one hp long cap P incl size (fun _ _ m => quiet ss sub inside pw safe m)
      spread incl
  exact ⟨a,ha.trans fit,q,hq,w,s,l,lo,hi,caps⟩

end OnlineReachabilityPreservers.ShiftWidth
