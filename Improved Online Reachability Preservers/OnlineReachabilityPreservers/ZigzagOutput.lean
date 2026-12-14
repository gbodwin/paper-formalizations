import OnlineReachabilityPreservers.ZigzagFrozen
import OnlineReachabilityPreservers.DetourHalfOutput

/-! For output averages any fixed positive share suffices. The terminal
support test can be evaluated without constructing a pruned family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L T r : ℕ} {rows : Fin p → List (Fin n)}
  {E : Finset (Fin p × Fin n)} {B : Finset (Fin p × Fin n × Fin n)}

def Enough (rows : Fin p → List (Fin n)) (h D L T r : ℕ)
    (B : Finset (Fin p × Fin n × Fin n)) (E : Finset (Fin p × Fin n)) :=
  0 < T*D*L*D ∧ (∑ i, (rows i).length) ≤
    r*((∑ i, (rows i).length) - loss rows h D L T B E)

theorem half_output (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (ok : HalfBridgeFree (Before rows) (h+4)) (positive : 0 < ∑ i, (rows i).length)
    (cov : Cover rows h T B E) (fit : Enough rows h D L T r B E) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ r*392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card ss univ).symm ▸ (show 0 < ∑ i, (rows i).length from positive))
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  obtain ⟨kept,sub,pay,safe⟩ := cov.prune ss ok large fit.1
  let K := ∑ i, (kept i).length
  have mass : M ≤ r*K := fit.2.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr pay))
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  by_cases small : K ≤ max n p
  · have low : K ≤ max (min n M) (min p M) := by omega
    have bound := mass.trans (Nat.mul_le_mul (show r ≤ r*392 by omega) low)
    obtain ⟨v,hv,q,hq,out,nd,free,gain,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := h+4) true
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,free,gain,cap,caps⟩
  have nd (j) := (sub j).nodup (ss j)
  have legal : HalfBridgeFree (Before kept) (h+4) :=
    localOrderAdmissible_of_sublist (half := true) ss sub ok
  obtain ⟨v,hv,q,hq,out,simple,free,gain,cap,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := K) (k := h+4)
      kept nd true (half_rectangles nd legal (by omega) le_rfl safe) hn hp (by omega) (by omega)
      (show K ≤ 2*K by omega) le_rfl
  exact ⟨v,hv,q,hq,out,simple,free,mass.trans
    ((Nat.mul_le_mul_left _ gain).trans_eq (mul_assoc ..).symm),cap.trans upper,caps⟩

theorem literal_half_output (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (ok : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (cov : Cover rows h T B E) (fit : Enough rows h D L T r B E) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 18*(r*392)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := h+4)
    rows distinct ne ss ok (by omega) hn hp dense
    (fun _ => half_output ss large ok (hn.trans_le dense) cov fit)

end OnlineReachabilityPreservers.DescendingReturn
