import OnlineReachabilityPreservers.SpanChoice
import OnlineReachabilityPreservers.SpanSplit

/-! One fixed width works after short cycles are removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p k g : ℕ}

def selectionCost (g k : ℕ) :=
  if k ≤ 2*g+12 then 4*(2*g+7)*(2*g+9) else (4*(2*(g+1)+7)*(2*(g+1)+9))*(8*(g+3))

theorem selectionCost_pos (g k : ℕ) : 0 < selectionCost g k := by
  unfold selectionCost
  split <;> positivity

theorem select_for_cutoff (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup) (W g k : ℕ) :
    ∃ T, (∀ i, T i ⊆ (rows i).toFinset) ∧
      (∑ i, (rows i).length) ≤ selectionCost g k * ∑ i, (T i).card ∧ Supply rows W g T ∧
      (2*g+12 < k → Double rows W g T) := by
  unfold selectionCost
  split
  · obtain ⟨T,sub,mass,ok⟩ := select rows ss W g
    exact ⟨T,sub,mass,ok,fun _ => by omega⟩
  obtain ⟨U,sub,mass,base⟩ := select rows ss W (g+1)
  obtain ⟨T,inside,share,ok⟩ := reserve (g := g) base
  refine ⟨T,fun i => (inside i).trans (sub i),?_,ok.basic,fun _ => ok⟩
  rw [mul_assoc _ (8*(g+3))]
  exact mass.trans (Nat.mul_le_mul_left _ share)

theorem trim (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (h : Clean rows k g)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ (16*((selectionCost g k)*(4*(2*(selectionCost g k)))))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let W := M/p
  have pos : 0 < W := Nat.div_pos long hp
  obtain ⟨T,sub,share,side,extra⟩ := select_for_cutoff rows ss W g k
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans_eq (splitListPaths_size rows ss W)
  rw [← total] at share
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    change p*W + M/W*W ≤ 2*M
    have a : p*W ≤ M := Nat.mul_div_le M p
    have b := Nat.div_mul_le_self M W
    omega
  let C := selectionCost g k
  have posC : 0 < C := selectionCost_pos g k
  exact full_capacity_trim (r := C) pieces simple (split ss h side extra)
    hn hp dense long le_rfl (by positivity : 0 < 2*C)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 C _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _)) share upper

end OnlineReachabilityPreservers.Span
