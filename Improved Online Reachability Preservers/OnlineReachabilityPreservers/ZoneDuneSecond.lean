import OnlineReachabilityPreservers.ZoneDuneFirst

/-! Combining the two choices leaves every active incidence a continuation and many terminal labels, all unused by the active family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

def Supported (rows out : Fin p → List (Fin n)) (L : ℕ) : Prop :=
  ∀ ⦃i y⦄, y ∈ out i → ∃ b, out b = [] ∧
    ∃ c : Fin L ↪ Fin p, ∀ l, out (c l) = [] ∧ Landing rows b y (c l)

theorem second (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 2) (H : Finset (Fin n)) (inside : ∀ i, ∀ v ∈ rows i, v ∈ H)
    (pos : 0 < L) :
    ∃ out : Fin p → List (Fin n),
      (∀ i, (out i).Sublist (rows i)) ∧ Supported rows out L ∧
      4949*(20 * (∑ i, (rows i).length)) ≤ 125000 * (∑ i, (out i).length) +
        4949*(41*H.card + 25*(p*(2000*L))) := by
  classical
  obtain ⟨mid,Y,S,sub,on,ready,pay⟩ := first ss free rich H inside L
  have nd i := (sub i).nodup (ss i)
  obtain ⟨g,cap⟩ := groups pos (fun i => (mid i).length) Y
    (fun y => (incident mid y).card) S (fun y m => (ready y m).1)
  obtain ⟨out,part,idle,kept,le⟩ :=
    crop nd Y on g (fun y => (hits (S y) g).card < L)
  refine ⟨out,fun i => (part i).trans (sub i),?_,?_⟩
  · intro i y active
    obtain ⟨b,away,witness⟩ := (ready y (on i y ((part i).subset active))).2
    obtain ⟨c,good⟩ := witness g (le_of_not_gt (kept i y active))
    have off : out b = [] := by
      have a := (part b).length_le
      rw [away,List.length_nil] at a
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨b,off,c,fun l => ⟨idle _ (good l).1,(good l).2⟩⟩
  have sum : (∑ v ∈ Y, (incident mid v).card) ≤ ∑ i, (mid i).length :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (total nd)
  omega

end OnlineReachabilityPreservers.Detour.Dune
