import OnlineReachabilityPreservers.DeltaScores

/-! Retain marked positions using the original averages and budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Delta
open Finset River MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {S : Finset (Fin p)}

theorem clean (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (frame : Frame rows (4*M/p) S) (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (ready : Ready rows (4*M/p) S T) (gain : 33*M ≤ 50*∑ i, (T i).card) :
    Result n p M := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have mass : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans
      ((splitListPaths_size rows ss W).trans_le upper)
  have legal : BridgeFree (Before pieces) 8 :=
    Delta.legal ss free frame ready
  have slots : 31*(univ : Finset (ListBlockIndex rows W)).card ≤ 39*p := by
    have cap := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at cap
    have few := River.slots hp long (Nat.div_mul_le_self M W)
    rw [card_univ]
    have lim := cap.trans (Nat.add_le_add_left (Nat.div_le_div_right (c:=W) upper) _)
    change Fintype.card (ListBlockIndex rows W) ≤ p + M/W at lim
    omega
  obtain ⟨B,_,fit,pay⟩ := trim_weights_ratio univ (fun j => (pieces j).length)
    (by decide : 31 ≤ 39) slots
  let out (j : B) := pieces j.val
  let K := ∑ j, (out j).length
  have eq : K = ∑ j ∈ B, (pieces j).length := B.sum_coe_sort (fun j => (pieces j).length)
  have cap : K ≤ M := eq.trans_le ((sum_le_sum_of_subset (subset_univ B)).trans mass)
  have ok : BridgeFree (Before out) 8 := by
    intro d size
    exact ⟨fun b => (legal size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
  have enough : (131/250:ℝ)*M ≤ K := by
    rw [← eq] at pay
    have retained : 33*M ≤ 50*∑ j, (pieces j).length := by rwa [total]
    have qa : 131*M ≤ 250*K := by omega
    have ra : (131:ℝ)*M ≤ 250*K := by exact_mod_cast qa
    linarith
  exact regularization_list_frozen_full_of_width_capped_rows out (fun j => simple j.val) ok
    hn hp dense (by omega) (by decide) (by simpa only [Fintype.card_coe] using fit)
    (fun j => (inside j.val).length_le.trans (localPathBlock_length _ (ss _) pos _))
    cap enough (by norm_num)

variable {thin : Fin p → List (Fin n)}

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (part : ∀ i, (thin i).Sublist (rows i)) (frame : Frame thin (4*(∑ i, (rows i).length)/p) S)
    (sub : ∀ i, T i ⊆ (thin i).toFinset)
    (ready : Ready thin (4*(∑ i, (rows i).length)/p) S T)
    (gain : 33*(∑ i, (rows i).length) ≤ 50*∑ i, (T i).card) :
    Result n p (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  exact clean (fun i => (part i).nodup (ss i))
    (localOrderAdmissible_of_sublist (half:=false) ss part free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (part i).length_le) frame sub ready gain

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (part : ∀ i, (thin i).Sublist (rows i)) (frame : Frame thin (4*(∑ i, (rows i).length)/p) S)
    (sub : ∀ i, T i ⊆ (thin i).toFinset)
    (ready : Ready thin (4*(∑ i, (rows i).length)/p) S T)
    (gain : 33*(∑ i, (rows i).length) ≤ 50*∑ i, (T i).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long =>
      indexed ss free hn hp dense long part frame sub ready gain)

end OnlineReachabilityPreservers.Delta
