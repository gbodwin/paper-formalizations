import OnlineReachabilityPreservers.ZoneEmberCount

/-! After the three selections, all remaining crossings can be charged simultaneously. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open AllCrossings

theorem select (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (D : ℕ) (pos : 0 < L) (pw : 0 < W) (room : (∑ i, (rows i).length) ≤ p*W) :
    ∃ core : Fin p → List (Fin n), (∀ i, (core i).Sublist (rows i)) ∧
      (∑ i, (starts core W h i).length)*D*L*D ≤ p^2 ∧
      95*(∑ i, (rows i).length) ≤ 100*(∑ i, (core i).length) +
        12600*(n*(2*D+1)) + 200000*(p*L) := by
  have six : HalfBridgeFree (Before rows) 6 := fun _ le => free (by omega)
  obtain ⟨C,old,r,first⟩ := clip ss six D
  obtain ⟨mid,cut,fee⟩ := vertex (fun i => (r.sub i).nodup (ss i)) pos
  have inside (i) := (cut.sub i).trans (r.sub i)
  have ok : HalfBridgeFree (Before mid) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss inside six
  obtain ⟨B,core,t,last⟩ := clip (fun i => (inside i).nodup (ss i)) ok D
  have sub (i) := (t.sub i).trans (inside i)
  have size := (sum_le_sum (s := univ) fun i _ => (sub i).length_le).trans room
  refine ⟨core,sub,count ss sub t.sub free (pack ss r cut t) size pw,?_⟩
  rw [show p*(2000*L) = 2000*(p*L) by ring] at fee
  omega

end OnlineReachabilityPreservers.Detour.Ember
