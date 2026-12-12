import OnlineReachabilityPreservers.RavelLayerGrowth

/-! The rows left after r rounds are confined to a late part of the
arrival order and lose a prefix in each round. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p D r : ℕ} {rows : Fin p → List (Fin n)}

theorem strip_length (ss : ∀ i, (rows i).Nodup) (D : ℕ) (i : Fin p) :
    (strip rows D i).length ≤ (rows i).length - (D*(total rows / p)+3) := by
  have sub : (strip rows D i).Sublist (rows i) := List.filter_sublist
  let S := (strip rows D i).toFinset
  let I := Ico (D*(total rows / p)+3) (rows i).length
  have into : (S : Set (Fin n)).MapsTo (rows i).idxOf ↑I := by
    intro x hx
    have h := List.mem_toFinset.mp hx
    exact mem_Ico.mpr ⟨initial h,List.idxOf_lt_length_of_mem (sub.subset h)⟩
  have inj : Set.InjOn (rows i).idxOf ↑S := by
    intro x hx y _ eq
    exact (List.idxOf_inj (sub.subset (List.mem_toFinset.mp hx))).mp eq
  have le := card_le_card_of_injOn _ into inj
  simpa only [S,I,Nat.card_Ico,List.toFinset_card_of_nodup (sub.nodup (ss i))] using le

theorem length (ss : ∀ i, (rows i).Nodup) (D r : ℕ) (i : Fin p) :
    let W := total (layer rows D r) / p
    (layer rows D r i).length ≤ (rows i).length - r*(D*W+3) := by
  induction r with
  | zero => simp [layer]
  | succ t ih =>
    let a := layer rows D t
    have nd (i) : (a i).Nodup := (layer_sub rows D t i).nodup (ss i)
    have le : total (strip a D) ≤ total a := (Nat.le_add_right ..).trans_eq (strip_total nd D)
    have fee := Nat.mul_le_mul_left t (Nat.add_le_add_right
      (Nat.mul_le_mul_left D (Nat.div_le_div_right (c := p) le)) 3)
    have single := strip_length nd D i
    change (a i).length ≤ (rows i).length - t*(D*(total a/p)+3) at ih
    change (strip a D i).length ≤ (rows i).length - (t+1)*(D*(total (strip a D)/p)+3)
    rw [Nat.succ_mul]
    have fee' := Nat.mul_le_mul_left D (Nat.div_le_div_right (c := p) le)
    omega

/-- The total suffix capacity after charging the prefix at the final mean. -/
def capacity (rows : Fin p → List (Fin n)) (D r W : ℕ) :=
  ∑ i : Fin p, if r*(D+1) ≤ i.val then (rows i).length - r*(D*W+3) else 0

theorem capacity_bound (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v)
    {W : ℕ} (small : W ≤ total (layer rows D r)/p) :
    total (layer rows D r) ≤ capacity rows D r W := by
  apply sum_le_sum
  intro i _
  split
  · exact (length ss D r i).trans (Nat.sub_le_sub_left
      (Nat.mul_le_mul_left r (Nat.add_le_add_right (Nat.mul_le_mul_left D small) 3)) _)
  next h =>
    have nil : layer rows D r i = [] := by
      by_contra ne
      obtain ⟨_,hit⟩ := List.exists_mem_of_ne_nil _ ne
      exact h (arrival unique hit)
    simp [nil]

end OnlineReachabilityPreservers.Ravel
