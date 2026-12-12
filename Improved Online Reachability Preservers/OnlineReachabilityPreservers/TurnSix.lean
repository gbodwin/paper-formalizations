import OnlineReachabilityPreservers.TurnCore

/-! A two-sided triangle test for half cutoff six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ}

theorem output_of_core (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    {h k cost : ℕ} (pos : 0 < h) (range : k ≤ h+4)
    (kept : Fin p → List (Fin n)) (sub : ∀ i, (kept i).Sublist (rows i))
    (mass : (∑ i, (rows i).length) ≤ cost*(∑ i, (kept i).length))
    (legal : HalfBridgeFree (Before kept) k) (safe : NoCycle kept h)
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ (cost*392)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  let K := ∑ j, (kept j).length
  have upper : K ≤ M := sum_le_sum fun j _ => (sub j).length_le
  change M ≤ cost*K at mass
  by_cases small : K ≤ max n p
  · have low : K ≤ max (min n M) (min p M) := by omega
    have bound := mass.trans (Nat.mul_le_mul (show cost ≤ cost*392 by omega) low)
    obtain ⟨v,hv,q,hq,out,nd,ok,gain,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := k) true
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,gain,cap,caps⟩
  have nd (j) := (sub j).nodup (ss j)
  obtain ⟨v,hv,q,hq,out,simple,ok,gain,cap,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := K) (k := k)
      kept nd true (half_rectangles nd legal pos range safe) hn hp (by omega) (by omega)
      (show K ≤ 2*K by omega) le_rfl
  exact ⟨v,hv,q,hq,out,simple,ok,mass.trans
    ((Nat.mul_le_mul_left _ gain).trans_eq (mul_assoc ..).symm),cap.trans upper,caps⟩

def turnCost (r : ℕ) := 2*((2*(4*(2*(r+1)))^2)*392)

theorem turn_indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length)
    (few : FewTurns rows r ((∑ i, (rows i).length)/12)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ turnCost r*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  obtain ⟨E,size,ok⟩ := few.erase ss
  let kept := erasePieceIncidences rows E
  let K := ∑ i, (kept i).length
  have sub := erasePieceIncidences_sublist rows E
  have lost := erasePieceIncidences_mass_add_loss ss univ E
  have upper := card_le_card (inter_subset_right (s₁ := pieceIncidences rows univ) (s₂ := E))
  change K + _ = M at lost
  change E.card ≤ 6*(M/12) at size
  change 0 < M at positive
  have gain : M ≤ 2*K := by omega
  have legal : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) (paths := rows) (kept := kept) ss sub free
  have simple (i) := (sub i).nodup (ss i)
  obtain ⟨out,part,mass,good,safe⟩ := turn_core kept simple legal ok
  obtain ⟨v,hv,q,hq,out,nd,freeOut,lo,hi,caps⟩ := output_of_core kept simple
    (by decide : 0 < 2) (by decide : 6 ≤ 2+4) out part mass good safe (show 0 < K by omega)
  exact ⟨v,hv,q,hq,out,nd,freeOut,gain.trans ((Nat.mul_le_mul_left 2 lo).trans_eq
    (mul_assoc ..).symm),hi.trans (show K ≤ M by omega),caps⟩

theorem turn_literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (few : FewTurns rows r ((∑ i, (rows i).length)/12)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*turnCost r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
    rows distinct ne ss free (by decide) hn hp dense
    (fun _ => turn_indexed rows ss free (hn.trans_le dense) few)

end OnlineReachabilityPreservers.Detour
