import OnlineReachabilityPreservers.HalfSixGridOutput

/-! Count marked positions after splitting only selected rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.MixedBlock
open Finset
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

def marked (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n))
    (j : ListBlockIndex rows W) := (splitListPaths rows W j).filter fun x => decide (x ∈ T j.fst)

theorem mem_marked {T : Fin p → Finset (Fin n)} {j : ListBlockIndex rows W} {x : Fin n} :
    x ∈ marked rows W T j ↔ x ∈ rows j.fst ∧ (rows j.fst).idxOf x / W = j.snd.val ∧ x ∈ T j.fst := by
  simp [marked,splitListPaths,mem_localPathBlock,and_assoc]

theorem mass (path : List (Fin n)) (ss : path.Nodup) (S : Finset (Fin n))
    (sub : S ⊆ path.toFinset) (W : ℕ) :
    (∑ j : Fin (blockCount path.toFinset W),
      ((localPathBlock path W j.val).filter fun x => decide (x ∈ S)).length) = S.card := by
  have count := card_eq_sum_card_fiberwise (s := S) (t := range (blockCount path.toFinset W))
    (f := fun x => path.idxOf x / W) (by
      intro x hx
      change path.idxOf x / W ∈ range (blockCount path.toFinset W)
      rw [mem_range,blockCount,List.toFinset_card_of_nodup ss]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (List.idxOf_lt_length_of_mem
        (List.mem_toFinset.mp (sub hx))).le))
  rw [count,Fin.sum_univ_eq_sum_range (fun j => ((localPathBlock path W j).filter fun x => decide (x ∈ S)).length)]
  apply sum_congr rfl
  intro j _
  have nd : ((localPathBlock path W j).filter fun x => decide (x ∈ S)).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup ss)
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext x
  simp only [List.mem_toFinset,List.mem_filter,mem_localPathBlock,decide_eq_true_eq,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨List.mem_toFinset.mp (sub h.1),h.2⟩,h.1⟩⟩

def active (rows : Fin p → List (Fin n)) (W : ℕ) (A : Finset (Fin p)) :=
  (univ : Finset (ListBlockIndex rows W)).filter fun j => j.fst ∈ A

theorem by_row (rows : Fin p → List (Fin n)) (W : ℕ) (A : Finset (Fin p))
    (f : ListBlockIndex rows W → ℕ) :
    (∑ j : active rows W A, f j.val) =
      ∑ i, if i ∈ A then ∑ j : Fin (blockCount (rows i).toFinset W), f ⟨i,j⟩ else 0 := by
  refine (sum_attach (active rows W A) f).trans ?_
  rw [active,sum_filter]
  change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
    if j.fst ∈ A then f j else 0) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [h]

end OnlineReachabilityPreservers.MixedBlock
