import OnlineReachabilityPreservers.ShortFullCore

/-! Cap the path lengths and fit the path budget. The saved mass depends
on how many high-degree vertices the input had. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

variable {M : ℕ}

theorem width (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (room : Room n p h) (hp : 0 < p) (tall : 8*n ≤ M)
    (mass : (∑ i, (rows i).length) = M) :
    ∃ (H : Finset (Fin n)) (q : ℕ) (_ : q ≤ p) (out : Fin q → List (Fin n)),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) (h+5) ∧
      (∀ i, ∀ v ∈ out i, v ∈ H) ∧ (∀ i, (out i).length ≤ 4*M/p) ∧
      (∑ i, (out i).length) ≤ M ∧
      31*(10*M) ≤ 39*(10*(∑ i, (out i).length))+31*(40*(n-H.card)+n) := by
  classical
  let W := 4*M/p
  have pn : p ≤ n := (Nat.le_mul_of_pos_left p (by omega : 0 < 200*(h+1))).trans room.1
  have pos : 0 < W := Nat.div_pos (by omega) hp
  obtain ⟨H,r,part,inside,ok,rich,kept⟩ := core rows ss free
  have nd i := (part i).nodup (ss i)
  have upper : (∑ i, (r i).length) ≤ M :=
    (sum_le_sum (fun i _ => (part i).length_le)).trans_eq mass
  have charge := small nd ok rich room hp tall upper
  obtain ⟨pieces,sub,full,eq⟩ := Crossing.split nd ok large W
  let J := ListBlockIndex r W
  have slots : 31*(univ : Finset J).card ≤ 39*p := by
    have size := blockIndex_card_precise (fun i => (r i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (nd _)] at size
    have limit : Fintype.card J ≤ p + M/W :=
      size.trans (Nat.add_le_add_left (Nat.div_le_div_right upper) _)
    have pay : 31*(M/W) ≤ 8*p := large_average_width_budget hp (by omega)
    rw [card_univ]
    omega
  obtain ⟨B,_,fit,paid⟩ := trim_weights_ratio univ (fun i => (pieces i).length)
    (show 31 ≤ 39 by decide) slots
  let q := B.card
  let e : Fin q ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let f : Fin q ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  let out i := pieces (f i)
  have size : (∑ i, (out i).length) = ∑ i ∈ B, (pieces i).length := by
    exact (e.sum_comp (fun i : B => (pieces i.val).length)).trans (B.sum_coe_sort (fun i => (pieces i).length))
  refine ⟨H,q,fit,out,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (sub (f i)).nodup (List.filter_sublist.nodup (nd _))
  · intro d le
    exact ⟨fun b => (full le).false (b.mapPaths f f.injective (fun _ _ _ step => step))⟩
  · intro i v on
    exact inside _ v (mem_localPathBlock.mp ((sub (f i)).subset on)).1
  · exact fun i => (sub (f i)).length_le.trans (localPathBlock_length _ (nd _) pos _)
  · rw [size]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans
      ((Nat.le_add_right _ _).trans (eq.trans_le upper))
  rw [size]
  change 10 * Crossing.cost r W h ≤ n at charge
  change 31*(∑ j, (pieces j).length) ≤ 39*(∑ i ∈ B, (pieces i).length) at paid
  omega

end OnlineReachabilityPreservers.ShortFull
