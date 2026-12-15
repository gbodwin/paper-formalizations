import OnlineReachabilityPreservers.MapleRetention

/-! Turn a small maximum packing into a set of split incidences paying both original lower caps. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable {U S : Finset (I × V)} {k q d b C M : ℕ} {half : Bool}

theorem restrict_supports (part : S ⊆ U) :
    supports rows half k S ⊆ supports rows half k U := by
  classical
  intro e m
  exact mem_filter.mpr ⟨mem_powerset.mpr ((Birch.inside m).trans part),(mem_filter.mp m).2⟩

theorem pays (part : S ⊆ U) (amount : 61*M ≤ 120*S.card)
    (ok : ∀ e ∈ supports rows half k U, ¬ e ⊆ S) : Pays rows half k M S := by
  have empty : supports rows half k S = ∅ := eq_empty_iff_forall_notMem.mpr
    fun e m => ok e (restrict_supports part m) (Birch.inside m)
  have eq : value S (supports rows half k S) = (S.card:ℝ) := by
    simp [empty,value,Larch.star,score,survival]
  rw [Pays,eq]
  exact_mod_cast amount

def Rich (F : Finset (Finset (I × V))) (K q d : ℕ) : Prop :=
  ∀ (tags : Finset (I × V) → Finset (Finset (I × V))) (b C : ℕ),
    Rules F tags q b C → ∃ P ⊆ F, Fits tags P (96*d) C ∧ d*K < P.card*b

theorem alternative (mass : 49*M ≤ 60*U.card) (enough : 61 ≤ 96*rate q d)
    (pos : 0 < d) (bad : ¬ ∃ S ⊆ U, Pays rows half k M S) :
    Rich (supports rows half k U) U.card q d := by
  intro tags b C rule
  by_contra! small
  obtain ⟨S,part,amount,ok⟩ := select (fun _ m => Birch.inside m) rule mass enough pos
    (fun P sub fit => small P sub fit)
  exact bad ⟨S,part,pays part amount ok⟩

end OnlineReachabilityPreservers.Maple
