import OnlineReachabilityPreservers.FanTriangles

/-! A two-level packing test for half cutoff six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ}

def sixCost (r : ℕ) := 2*(((4*(2*(5*r+1)))^2)^2*392)

theorem six_indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length)
    (few : FewLoaded rows r ((∑ i, (rows i).length)/12)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ sixCost r*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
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
  obtain ⟨v,hv,q,hq,out,nd,freeOut,lo,hi,caps⟩ := fan_indexed kept (fun i => (sub i).nodup (ss i))
    (by decide : 0 < 2) (Nat.succ_pos _) (by decide) legal ok.cover (show 0 < K by omega)
  exact ⟨v,hv,q,hq,out,nd,freeOut,gain.trans ((Nat.mul_le_mul_left 2 lo).trans_eq
    (mul_assoc ..).symm),hi.trans (show K ≤ M by omega),caps⟩

theorem six_literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (few : FewLoaded rows r ((∑ i, (rows i).length)/12)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*sixCost r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
    rows distinct ne ss free (by decide) hn hp dense
    (fun _ => six_indexed rows ss free (hn.trans_le dense) few)

end OnlineReachabilityPreservers.Detour
