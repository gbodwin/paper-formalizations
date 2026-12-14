import OnlineReachabilityPreservers.QuayTrim

/-! Only pay for the interval of slots in which each color can occur. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open River MixedBlock Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem count (A : Finset (ListBlockIndex rows W)) (lo hi : Fin p → ℕ)
    (valid : ∀ j ∈ A, lo j.fst ≤ j.snd.val ∧ j.snd.val < hi j.fst) :
    A.card ≤ ∑ i, (hi i - lo i) := by
  let B := univ.sigma (fun i => Ico (lo i) (hi i))
  have size : B.card = ∑ i, (hi i - lo i) := by simp [B,card_sigma]
  rw [← size]
  let f : ListBlockIndex rows W → Σ _ : Fin p, ℕ := fun j => ⟨j.fst,j.snd.val⟩
  apply card_le_card_of_injOn f
  · exact fun j hj => mem_sigma.mpr ⟨mem_univ _,mem_Ico.mpr (valid j hj)⟩
  rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
  have eq : i = j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun z => z.snd) h))

theorem charge (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (legal : BridgeFree (Before (marked rows (4*M/p) T)) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M)
    (lo hi : Fin p → ℕ)
    (inside : ∀ i, ∀ x ∈ T i, lo i ≤ (rows i).idxOf x/(4*M/p) ∧
      (rows i).idxOf x/(4*M/p) < hi i)
    (room : 2*((∑ i, (hi i-lo i))*(4*M/p)) ≤ 7*M) :
    1000*(∑ i, (T i).card) < 257*M + 68*((∑ i, (hi i-lo i))*(4*M/p)) := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  let all := marked rows W T
  let A := univ.filter fun j => all j ≠ []
  have slots := count A lo hi (by
    intro j hj
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (mem_filter.mp hj).2
    obtain ⟨_,e,on⟩ := mem_marked.mp m
    rw [← e]
    exact inside _ x on)
  let pieces (j : A) := all j.val
  have under (j : A) : (pieces j).Sublist (splitListPaths rows W j.val) := List.filter_sublist
  have simple (j : A) := (under j).nodup (List.filter_sublist.nodup (ss _))
  have valid : BridgeFree (Before pieces) 8 := by
    intro d size
    exact ⟨fun b => (legal size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
  have mass : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    have eq : (∑ j, (pieces j).length) = ∑ j, (all j).length := by
      rw [show (∑ j, (pieces j).length) = ∑ j ∈ A, (all j).length from
        A.sum_coe_sort (fun j => (all j).length)]
      apply sum_subset (subset_univ A)
      intro j _ off
      simp [A] at off
      rw [off];rfl
    rw [eq]
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), (all j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have cap : (∑ j, (pieces j).length) ≤ M := by
    rw [mass]
    exact le_trans (sum_le_sum fun i _ =>
      (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))) upper
  have width := Nat.mul_le_mul_right W slots
  rw [← Fintype.card_coe] at width
  by_contra! high
  exact fail (Quay.clean pieces simple valid hn hp dense long
    ((Nat.mul_le_mul_left 2 width).trans room)
    (fun j => (under j).length_le.trans (localPathBlock_length _ (ss _) pos _)) cap
    (by rw [mass]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 68 width) _) high))

end OnlineReachabilityPreservers.Quay
