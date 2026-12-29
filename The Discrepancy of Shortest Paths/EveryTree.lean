import HalfMass
import Mathlib.Data.Finset.Prod
/- A fixed restriction works against every coloring. For each nonempty
   row, toggling one column makes exactly one of the two row sizes odd. -/
namespace PathDiscrepancy.HalfMass
open Finset Reconstruction Ordered
variable {X I V : Type*} [DecidableEq X] [Fintype X]

omit [Fintype X] in
theorem toggle_count (s : Finset X) {i : X} (mem : i ∈ s) (x : Word X) :
    1 ≤ (s.filter (fun j => x j)).card % 2 +
      (s.filter (fun j => Reconstruction.flip i x j)).card % 2 := by
  have h : ((s.erase i).filter (fun j => Reconstruction.flip i x j)) =
      ((s.erase i).filter (fun j => x j)) := by
    ext j
    by_cases e : j = i <;> simp [e,Reconstruction.flip]
  have ne : i ∉ (s.erase i).filter (fun j => x j) := by simp
  conv_rhs =>
    rw [← insert_erase mem,filter_insert,filter_insert,h]
  cases e : x i <;> simp [e,Reconstruction.flip,card_insert_of_notMem ne]

theorem many (P Q : Finset I) (inc : Q ⊆ P) (row : I → Finset X)
    (nonempty : ∀ i ∈ Q, (row i).Nonempty) (U : Finset X) (sub : ∀ i ∈ P, row i ⊆ U) :
    ∃ Y ⊆ U, ∀ c, Q.card ≤ 2 * RMS.squares P row Y c := by
  let f (i : I) (x : Word X) := ((row i).filter (fun j => x j)).card % 2
  have avg (i : I) (hi : i ∈ Q) : (∑ _x : Word X, 1) ≤ ∑ x : Word X, 2*f i x := by
    obtain ⟨j,hj⟩ := nonempty i hi
    have eq : ∑ x, f i (Reconstruction.flip j x) = ∑ x, f i x :=
      Fintype.sum_equiv (involution j) _ _ (fun _ => rfl)
    have h := sum_le_sum (s := univ) (fun x _ => toggle_count _ hj x)
    change _ ≤ ∑ x, (f i x + f i (Reconstruction.flip j x)) at h
    rw [sum_add_distrib,eq,← two_mul,mul_sum] at h
    exact h
  have pick : ∃ x, Q.card ≤ ∑ i ∈ Q, 2*f i x := by
    by_contra! bad
    have tot := sum_le_sum avg
    rw [sum_comm,sum_comm (s := Q)] at tot
    simp only [sum_const,smul_eq_mul,mul_one] at tot
    have less := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => bad x)
    rw [sum_const,smul_eq_mul] at less
    exact less.not_ge tot
  obtain ⟨x,hx⟩ := pick
  refine ⟨U.filter (fun j => x j),filter_subset _ _,fun c => hx.trans ?_⟩
  rw [RMS.squares,mul_sum]
  apply le_trans (sum_le_sum_of_subset inc)
  apply sum_le_sum
  intro i hi
  have eq : (U.filter (fun j => x j)) ∩ row i = (row i).filter (fun j => x j) := by
    ext j
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub i hi h.1,h.2⟩,h.1⟩⟩
  apply Nat.mul_le_mul_left
  rw [linearAnswer_eq,eq]
  have := mod_two ((row i).filter (fun j => x j)) c
  unfold f
  by_cases z : ((row i).filter (fun j => x j)).card % 2 = 0
  · rw [z]; exact Nat.zero_le _
  have a : 0 < (∑ j ∈ (row i).filter (fun j => x j), sign (c j)).natAbs := by omega
  have b := Nat.pow_pos a (n := 2)
  omega

variable [DecidableEq V] [Fintype V]
omit [DecidableEq V] in
theorem every (hn : 2 ≤ Fintype.card V) (row : V × V → Finset X)
    (off : ∀ x y, x ≠ y → (row (x,y)).Nonempty)
    (U : Finset X) (sub : ∀ i, row i ⊆ U) :
    ∃ Y ⊆ U, ∀ c, (univ : Finset (V × V)).card ≤ 4 * RMS.squares univ row Y c := by
  obtain ⟨Y,inside,h⟩ := many univ (univ : Finset V).offDiag (subset_univ _) row
    (fun i hi => off _ _ (mem_offDiag.mp hi).2.2) U (fun i _ => sub i)
  refine ⟨Y,inside,fun c => ?_⟩
  have a := h c
  rw [offDiag_card,card_univ] at a
  rw [card_univ,Fintype.card_prod]
  have z := Nat.mul_le_mul_right (Fintype.card V) hn
  omega

def Universal {Z : Type*} [DecidableEq Z] (row : V × V → Finset Z) :=
  ∀ U, (∀ i, row i ⊆ U) → ∃ Y ⊆ U, ∀ c,
    (univ : Finset (V × V)).card ≤ 4 * RMS.squares univ row Y c

theorem all_pairs (hn : 2 ≤ Fintype.card V) (T : V → V → List V)
    (start : ∀ x y, (T x y).head? = some x)
    (stop : ∀ x y, (T x y).getLast? = some y) :
    Universal (fun i : V × V => (T i.1 i.2).toFinset) ∧
    Universal (fun i : V × V => Edges.row (T i.1 i.2)) ∧
    Universal (fun i : V × V => (pairs (T i.1 i.2)).toFinset) := by
  classical
  let _ : Fintype (Sym2 V) := Fintype.ofSurjective _ Sym2.mk_surjective
  have long (x y : V) (ne : x ≠ y) : ∃ z t, T x y = x :: z :: t := by
    obtain ⟨s,h⟩ := List.head?_eq_some_iff.mp (start x y)
    cases s with
    | nil => have k := stop x y; rw [h] at k; exact (ne (Option.some.inj k)).elim
    | cons z t => exact ⟨z,t,h⟩
  refine ⟨every hn _ ?_,every hn _ ?_,every hn _ ?_⟩ <;> intro x y ne <;>
    obtain ⟨z,t,h⟩ := long x y ne
  · exact ⟨x,by simp [h]⟩
  · exact ⟨s(x,z),by simp [Edges.row,Edges.edges,Edges.key,h,pairs]⟩
  exact ⟨(x,z),by simp [h,pairs]⟩
end PathDiscrepancy.HalfMass
