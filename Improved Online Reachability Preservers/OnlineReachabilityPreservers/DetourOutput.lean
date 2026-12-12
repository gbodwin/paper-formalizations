import OnlineReachabilityPreservers.DetourWalk

/-! Constant output-average regularization with a quadratic increase in input cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
open Finset
variable {n p h : ℕ}

theorem cutoff_le (large : 3 ≤ h) : h+5 ≤ h*(h+1)+1 := by nlinarith

/-- The retained rows are safe for every rectangle and every pair of widths. -/
theorem safe_core (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (large : 3 ≤ h) (free : BridgeFree (Before rows) (h*(h+1)+1)) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^h*∑ i, (kept i).length ∧
      NoShortOtherRowWalk kept (h+5) := by
  obtain ⟨kept,sub,mass,ok⟩ := eliminate_cycles rows ss (by omega : 0 < h) free
  have small : BridgeFree (Before rows) (h+5) := fun _ bound => free (bound.trans (cutoff_le large))
  exact ⟨kept,sub,mass,ok.noWalk (by omega) (localOrderAdmissible_of_sublist
    (half := false) (k := h+5) (paths := rows) (kept := kept) ss sub small)⟩

theorem indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (large : 3 ≤ h) (free : BridgeFree (Before rows) (h*(h+1)+1))
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ ((4*h)^h*392)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  obtain ⟨kept,sub,mass,safe⟩ := safe_core rows ss large free
  let K := ∑ j, (kept j).length
  have upper : K ≤ M := sum_le_sum fun j _ => (sub j).length_le
  change M ≤ (4*h)^h*K at mass
  by_cases small : K ≤ max n p
  · have low : K ≤ max (min n M) (min p M) := by omega
    have bound := mass.trans (Nat.mul_le_mul (show (4*h)^h ≤ (4*h)^h*392 by omega) low)
    obtain ⟨v,hv,q,hq,out,nd,ok,gain,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := h+5) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,gain,cap,caps⟩
  have nd (j) := (sub j).nodup (ss j)
  obtain ⟨v,hv,q,hq,out,simple,ok,gain,cap,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := K) (k := h+5)
      kept nd false (rectangles nd safe) hn hp (by omega) (by omega)
      (show K ≤ 2*K by omega) le_rfl
  exact ⟨v,hv,q,hq,out,simple,ok,mass.trans
    ((Nat.mul_le_mul_left _ gain).trans_eq (mul_assoc ..).symm),cap.trans upper,caps⟩

theorem literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (large : 3 ≤ h) (free : BridgeFree (Before rows) (h*(h+1)+1))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ (18*((4*h)^h*392))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := h+5)
    rows distinct ne ss (show BridgeFree (Before rows) (h+5) from
      fun _ bound => free (bound.trans (cutoff_le large))) (by omega) hn hp dense
    (fun _ => indexed rows ss large free (hn.trans_le dense))

end OnlineReachabilityPreservers.Detour
