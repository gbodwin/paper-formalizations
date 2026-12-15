import OnlineReachabilityPreservers.BirchCorners

/-! Only count bridges forbidden by the relevant rule and lying in the chosen set of cells. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable {k r : ℕ} {half : Bool} {U s : Finset (I × V)}

noncomputable def supports (rows : I → List V) (half : Bool) (k : ℕ)
    (U : Finset (I × V)) : Finset (Finset (I × V)) := by
  classical
  exact U.powerset.filter fun s => ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d,
    (half = true → b.arc (Fin.last d) < b.river) ∧ s = b.cornerIncidences

theorem inside (m : s ∈ supports rows half k U) : s ⊆ U := by
  classical
  exact mem_powerset.mp (mem_filter.mp m).1

theorem lengths (m : s ∈ supports rows half k U)
    (safe : localOrderAdmissible half r rows) : 2*r+2 ≤ s.card ∧ s.card ≤ 2*k := by
  classical
  obtain ⟨_,d,small,b,bad,rfl⟩ := mem_filter.mp m
  have h : r < d+2 := by
    apply lt_of_not_ge
    intro le
    cases half
    · exact (show BridgeFree (Before rows) r from safe) le |>.false b
    · exact (show HalfBridgeFree (Before rows) r from safe) le b (bad rfl)
  rw [size]
  omega

theorem avoid {kept : I → List V} {B : Finset (I × V)}
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (entry : ∀ i v, v ∈ kept i → (i,v) ∈ B) (chosen : B ⊆ U)
    (indep : ∀ s ∈ supports rows half k U, ¬ s ⊆ B) :
    localOrderAdmissible half k kept := by
  classical
  have kill (d) (small : d+2 ≤ k) (b : Bridge (Before kept) d)
      (bad : half = true → b.arc (Fin.last d) < b.river) : False := by
    let c : Bridge (Before rows) d := b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (ss i) (sub i) step)
    have st := corners b entry
    apply indep b.cornerIncidences _ st
    exact mem_filter.mpr ⟨mem_powerset.mpr (st.trans chosen),d,small,c,bad,rfl⟩
  cases half
  · exact fun d small => ⟨fun b => kill d small b (by simp)⟩
  · exact fun d small b late => kill d small b (fun _ => late)

end OnlineReachabilityPreservers.Birch
