import OnlineReachabilityPreservers.SpliceRepair

/-! Allow a tenth of the input mass for vertex repair, followed by at
most eight percent for path repair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem room {q : ℕ} (pos : 0 < q) (large : 8*q ≤ M) :
    31*(M/(4*M/q)) ≤ 8*q := by
  have rounded := four_average_width_product pos (M := M)
  have bound : 31*M ≤ 8*((4*M/q)*q) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.div_pos (by omega : q ≤ 4*M) pos)
  rw [mul_assoc,mul_assoc 8,mul_comm q]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans bound

theorem budget {V : Type*} [LinearOrder V] [Fintype V] (rows : Fin p → List V)
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (vRoom : 31*Fintype.card V ≤ 39*n)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M/n)
    (mass : (∑ i, (rows i).length) ≤ M) (share : 9*M ≤ 10*(∑ i, (rows i).length))
    (dense : 100*n*(h+1) ≤ M) (long : 100*p*h ≤ M)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ M^4) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let W := 4*M/p
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (100*p) (by omega : 0 < h)).trans long
  have pos : 0 < W := Nat.div_pos (by omega) hp
  obtain ⟨kept,sub,ok,_,paid⟩ := repair rows ss large free hn hp (by omega) mass dense long volume
  have fit : 31*Fintype.card (ListBlockIndex rows W) ≤ 39*p := by
    have slots := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at slots
    have lim : Fintype.card (ListBlockIndex rows W) ≤ p+M/W :=
      slots.trans (Nat.add_le_add_left (Nat.div_le_div_right mass) p)
    have b : 31*(M/W) ≤ 8*p := room hp (by omega)
    omega
  have nd (i) := (sub i).nodup (List.filter_sublist.nodup (ss i.fst))
  have cap (v) : (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*M/n := by
    refine (card_le_card ?_).trans ((splitListPaths_degree rows W v).trans (degree v))
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  have upper : (∑ i, (kept i).length) ≤ M :=
    (sum_le_sum fun i _ => (sub i).length_le).trans ((splitListPaths_size rows ss W).trans_le mass)
  exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := h+4)
    kept nd ok hn hp (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    vRoom fit (fun i => (sub i).length_le.trans (localPathBlock_length _ (ss i.fst) pos _))
    cap upper (by omega)

end OnlineReachabilityPreservers.Detour.Splice
