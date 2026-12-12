import OnlineReachabilityPreservers.EightGroupOutput
import OnlineReachabilityPreservers.EightGroupCore
import OnlineReachabilityPreservers.FullEightSqrt

/-! A necessary nested packing for failure of constant retention at full eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightGroup
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- The obstruction must persist through every repair and every grouping
retaining at least one fifth of the repaired mass. -/
def PersistentNesting (rows : Fin p → List (Fin n)) : Prop :=
  ∀ core f, Repair rows core f →
    let K := ∑ i, (core i).length
    let L := K/p
    ∀ S tag, Grouped core L f S tag → K ≤ 5*∑ i, (S i).card →
      ∃ B : Finset (Finset (Fin p × Fin n)), (∀ e ∈ B, Nest core L S tag e) ∧
        (B : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id ∧ K < 40*B.card

theorem indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 8) (positive : 0 < ∑ i, (rows i).length)
    (test : ¬ PersistentNesting rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ 600000000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : M ≤ 31250 * max n p
  · have bound : M ≤ 31250 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 8) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ (by decide : 31250 ≤ 600000000)),cap,caps⟩
  by_contra missing
  apply test
  intro core f repair K L S tag group share
  obtain ⟨B,pat,disj,T,sub,ok,cost⟩ := pack_or_erase core L S tag
  refine ⟨B,pat,disj,?_⟩
  by_contra! sparse
  have lower : M ≤ 31250*K := repair.lower
  have upper : K ≤ M := sum_le_sum fun i _ => (repair.sub i).length_le
  have legal : BridgeFree (Before core) 8 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (k := 8) (half := false)
      ss repair.sub free
  obtain ⟨v,hv,q,hq,out,ndout,okout,gain,cap,caps⟩ :=
    group.output (fun i => (repair.sub i).nodup (ss i)) repair.unique repair.safe legal
      repair.ranked hn hp (show n ≤ K by omega) (by omega) rfl rfl sub ok (by omega)
  exact missing ⟨v,hv,q,hq,out,ndout,okout,lower.trans
    ((Nat.mul_le_mul_left 31250 gain).trans_eq (by rw [← mul_assoc]; rfl)),cap.trans upper,caps⟩

theorem literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (test : ¬ PersistentNesting rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ (18*600000000)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := 8)
    rows distinct ne ss free (by decide) hn hp dense
    (fun _ => indexed rows ss free (hn.trans_le dense) test)

end OnlineReachabilityPreservers.EightGroup
