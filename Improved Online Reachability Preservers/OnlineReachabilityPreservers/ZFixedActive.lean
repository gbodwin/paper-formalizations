import OnlineReachabilityPreservers.ZFixedSample

/-! Remove only whole inactive parents before applying the split.
The positions used by the packing test are unchanged. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M d C : ℕ} {rows : Family n p} {S T : Fin p → Finset (Fin n)}

theorem active (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (one : HalfCrossing.Unique rows) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (incl : ∀ i, S i ⊆ (rows i).toFinset) (spread : Spread S M d)
    (sub : ∀ i, T i ⊆ S i) (share : M ≤ C * ∑ i, (T i).card)
    (quiet : Quiet rows (M/p) (k-4) T) :
    Clean n p k M (charge d (8*C^2)) := by
  classical
  let core (i : Fin p) := if (T i).Nonempty then rows i else []
  have back (i) : (core i).Sublist (rows i) := by unfold core; split <;> simp
  have live {i x} (on : x ∈ T i) : core i = rows i := ite_eq_left ⟨_,on⟩
  have unique : HalfCrossing.Unique core :=
    fun _ _ _ _ ne a b c d => one ne ((back _).subset a) ((back _).subset b)
      ((back _).subset c) ((back _).subset d)
  have legal : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (half := true) ss back free
  refine sample (fun i => (back i).nodup (ss i)) legal unique hp long
    ((sum_le_sum fun i _ => (back i).length_le).trans cap) T ?_ share ?_ spread sub
  · intro i x hit
    rw [live hit]
    exact incl i (sub i hit)
  intro i x hit cross
  obtain ⟨y,a,route,nd,off,len,on,lt⟩ := cross
  unfold HalfCrossing.block at lt
  rw [live hit] at on lt
  refine quiet i x hit ⟨y,a,route.lift ss back,nd,off,len,on,lt,?_⟩
  intro j m
  obtain ⟨u,hu⟩ := route.active m
  by_contra no
  simp [core,no] at hu

end OnlineReachabilityPreservers.FixedReturn
