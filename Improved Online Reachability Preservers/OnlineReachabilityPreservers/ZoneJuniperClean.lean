import OnlineReachabilityPreservers.ZoneJuniperReturns

/-! A sufficient test for regularity at the starting averages of a full
input. Only the launch and landing of each return must be disjoint. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Juniper
open Finset Delta River
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def Few (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  ∀ F ⊆ returns rows (4*M/p) univ, Apart F → 100*F.card ≤ 17*M

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (limit : Few rows (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  by_contra fail
  obtain ⟨F,sub,ok,pay⟩ := Juniper.obstruction (S:=univ) ss free hn hp dense long fail
    (thin:=rows) (fun _ => List.Sublist.refl _) (.inl ⟨meet,safe⟩)
  have := limit F sub ok
  omega

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (limit : Few rows (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long =>
      indexed ss free meet safe hn hp dense long limit)

end OnlineReachabilityPreservers.Juniper
