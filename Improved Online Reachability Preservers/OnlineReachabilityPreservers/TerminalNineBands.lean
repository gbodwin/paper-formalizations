import OnlineReachabilityPreservers.TerminalNineSlots

/-! Convert a pair of upper caps relative to a larger reference mass
to four bounds relative to the two output means. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Finset RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M C : ℕ} {rows : Fin p → List (Fin n)}

def bandCost (C : ℕ) := C * (25600 * (1024 * (Nat.log 2 (64*C) + 1)))

theorem from_caps (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (positive : 0 < M) (keep : M ≤ C * ∑ i, (rows i).length)
    (upper : (∑ i, (rows i).length) ≤ M) (len : ∀ i, p * (rows i).length ≤ 4*M)
    (deg : ∀ z, n * (occurrences (fun i => (rows i).toFinset) z).card ≤ 4*M) :
    Clean n p k M (bandCost C) := by
  let S := pieceIncidences rows univ
  have count : S.card = ∑ j, (rows j).length := pieceIncidences_card ss univ
  have pos := Nat.pos_of_mul_pos_left (positive.trans_le keep)
  have hit : S.Nonempty := card_pos.mp (count.symm ▸ pos)
  have paid {a : ℕ} (b : a ≤ 4*M) : 16*a ≤ 64*C*S.card := by
    rw [count]
    calc
      _ ≤ 16*(4*(C * ∑ j, (rows j).length)) :=
        Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ keep))
      _ = _ := by ring
  have fr : BandLimit S Prod.fst (64*C) := by
    refine .inr (fun i => ?_)
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (ss i)]
    have a : (S.image Prod.fst).card ≤ p := by simpa using card_le_univ (S.image Prod.fst)
    exact paid ((Nat.mul_le_mul_right _ a).trans (len i))
  have fg : BandLimit S Prod.snd (64*C) := by
    refine .inr (fun z => ?_)
    rw [projectionFiberCard_vertex]
    have a : (S.image Prod.snd).card ≤ n := by simpa using card_le_univ (S.image Prod.snd)
    exact paid ((Nat.mul_le_mul_right _ a).trans (deg z))
  obtain ⟨T,sub,active,rr,rg,dr,dg⟩ := exists_band_density_block Prod.fst Prod.snd hit fr fg
  let F := 1024*(Nat.log 2 (64*C)+1)
  have transfer {a : ℕ} {f : Fin p × Fin n → Fin a} (d : BandDensity (64*C) S T f) :
      (∑ i, (rows i).length) * (T.image f).card ≤ F*T.card*a := by
    rw [← count]
    exact d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image f)))
  obtain ⟨v,hv,q,hq,out,nd,ok,lower,cap,caps⟩ :=
    regularization_list_output_average_of_density_block (k := k) true rows ss free pos T sub
      active rr rg (by unfold F; positivity : 0 < F) (transfer dr) (transfer dg)
  refine ⟨v,hv,q,hq,out,nd,ok,?_,cap.trans upper,caps⟩
  rw [bandCost,mul_assoc]
  exact keep.trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers.TerminalNine
