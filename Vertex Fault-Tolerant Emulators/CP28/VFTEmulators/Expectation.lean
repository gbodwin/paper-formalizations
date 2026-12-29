import VFTEmulators.Clean

namespace VFTEmulators
open Finset
noncomputable section

variable {I Ω V : Type*} [DecidableEq Ω] [Fintype Ω] [DecidableEq V] [Fintype V] {d k : ℕ}

theorem event_count (A : Finset I) (ev : I → Finset Ω) :
    ∑ w : Ω, (A.filter fun i => w ∈ ev i).card = ∑ i ∈ A, (ev i).card := by
  calc
    _ = ∑ w : Ω, ∑ i ∈ A, if w ∈ ev i then 1 else 0 := by
      apply sum_congr rfl
      intro w _
      rw [← sum_filter,← card_eq_sum_ones]
    _ = ∑ i ∈ A, ∑ w : Ω, if w ∈ ev i then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,← card_eq_sum_ones]
      simp

theorem fixed_support (c : Fin d) {S : Finset V} (h : S.card = k) :
    d^k * (survive c S).card = Fintype.card (V → Fin d) := by
  rw [survive_count,← pow_add,Fintype.card_fun,Fintype.card_fin,← h]
  rw [Nat.add_sub_of_le S.card_le_univ]

theorem support_mean (c : Fin d) (A : Finset I) (S : I → Finset V)
    (h : ∀ i ∈ A, (S i).card = k) :
    d^k * (∑ w : V → Fin d, (A.filter fun i => w ∈ survive c (S i)).card) =
    A.card * Fintype.card (V → Fin d) := by
  rw [event_count A (fun i => survive c (S i)),mul_sum]
  refine (sum_congr rfl (g := fun _ => Fintype.card (V → Fin d))
    (fun i hi => fixed_support c (h i hi))).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]

/-- The probabilistic part of Lemma 3.8, separating out the path projection. -/
theorem projection_mean {T : Type*} [DecidableEq I] (c : Fin d)
    (A : Finset I) (S : I → Finset V) (h : ∀ i ∈ A, (S i).card = k+1)
    (P : (V → Fin d) → Finset T) (project : T → I)
    (inj : ∀ w, Set.InjOn project ↑(P w))
    (survives : ∀ w, ∀ p ∈ P w, project p ∈ A ∧ w ∈ survive c (S (project p))) :
    d^(k+1) * (∑ w, (P w).card) ≤ A.card * Fintype.card (V → Fin d) := by
  rw [← support_mean c A S h]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro w _
  rw [← card_image_of_injOn (inj w)]
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr (survives w p hp)

theorem lower_from_expectation {n d k X M σ : ℕ}
    (hm : 0 < M)
    (upper : d^(k+1) * X ≤ σ*M) (lower : n*M ≤ d*X) :
    n*d^k ≤ σ := by
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = d^k * (n*M) := by ring
    _ ≤ d^k * (d*X) := Nat.mul_le_mul_left _ lower
    _ = d^(k+1)*X := by ring
    _ ≤ _ := upper

end
end VFTEmulators
