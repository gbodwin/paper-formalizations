import BatchStep
set_option synthInstance.maxSize 512
namespace GreedyShortcuts.Batch
open Finset DirectedPaths GraphGreedy
variable {k : ℕ}
noncomputable def alg (k : ℕ) := system (graph k) (beta k) (by unfold beta; omega)

section
variable (A : FiniteGreedy.System (Pair k))
    (hA : A.candidates = candidates (graph k))
    (eq : ∀ H ⊆ candidates (graph k), A.potential H = potential (graph k) (beta k) H)
include hA eq

theorem run_shape (t : ℕ) (ht : t ≤ k) :
    let H := (A.run t).val
    late (k-t) H ∧ outside (k-t) H ∧ H.card = t := by
  induction t with
  | zero =>
    change late k ∅ ∧ outside k ∅ ∧ (∅ : State k).card = 0
    exact ⟨by intro e he; exact (notMem_empty _ he).elim,first,rfl⟩
  | succ t ih =>
    let m := k-(t+1)
    have hs : k-t = m+1 := by unfold m; omega
    have hi : m < k := by unfold m; omega
    let S := A.run t
    obtain ⟨hl,ho,hc⟩ := ih (by omega)
    rw [hs] at hl ho
    have hS : S.val ⊆ candidates (graph k) := S.property.trans hA.subset
    have hx := cost_exact hi hS hl
    have hb : 0 < budget k (m+1) := by
      have hh : 1 < 2^(m+1) := Nat.one_lt_two_pow (by omega)
      unfold budget endRank
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) (by omega)
    have hp : 0 < A.potential S.val := by
      rw [eq S.val hS]
      rw [← hx]
      exact Nat.add_pos_left hb _
    let e := A.bestEdge S hp
    have he : e.val ∈ candidates (graph k) := hA.subset e.property.1
    have best (f) (hf : f ∈ candidates (graph k)) := e.property.2 f (hA.symm.subset hf)
    obtain ⟨_,hl',ho'⟩ := force hi hS hl ho e.val he (by
      intro f hf
      rw [← eq _ (insert_subset he hS),← eq _ (insert_subset hf hS)]
      exact best f hf)
    have hc' := A.step_card_of_pos S hp
    rw [show S.val.card = t from hc] at hc'
    have hEq : (A.step S).val = insert e.val S.val := by
      simp only [FiniteGreedy.System.step,dite_eq_left hp,e]
    refine ⟨?_,?_,hc'⟩
    · rw [← hEq] at hl'; exact hl'
    · rw [← hEq] at ho'; exact ho'

theorem count :
    (A.run A.candidates.card).val.card = k := by
  obtain ⟨_,ho,hc⟩ := run_shape A hA eq k (Nat.le_refl k)
  rw [Nat.sub_self] at ho
  have hn : k ≤ A.candidates.card := hc.symm.trans_le (A.run_card_le k)
  have hz : A.potential (A.run k).val = 0 := by
    rw [eq _ ((A.run k).property.trans hA.subset)]
    apply sum_eq_zero
    intro e he
    apply ho _ he
    simp [allPairs,rectangle,live]
  have he := A.run_stable k hz (A.candidates.card-k)
  rw [Nat.add_sub_of_le hn] at he
  change (A.run A.candidates.card).val.card = k
  rw [he]
  exact hc

end

theorem output_size (k : ℕ) :
    (output (graph k) (beta k) (by unfold beta; omega)).card = k :=
  count (alg k) rfl (fun _ _ => rfl)

theorem vertex_count (k : ℕ) :
    Fintype.card (Node k) = 3*beta k-8 := by
  unfold Node Src
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold beta arm
  have := Nat.two_pow_pos k
  omega

/-- No universal constant can give the log-free claim, even past
an arbitrary size threshold, for the actual Algorithm 1 system. -/
theorem no_constant (C n₀ : ℕ) :
    ∃ k, n₀ ≤ Fintype.card (Node k) ∧
      C * (Fintype.card (Node k))^2 <
        (output (graph k) (beta k) (by unfold beta; omega)).card * (beta k)^2 := by
  let k := n₀+9*C+1
  refine ⟨k,?_,?_⟩
  · rw [vertex_count]
    have := Nat.two_pow_pos k
    have h : n₀ ≤ k := by unfold k; omega
    unfold beta arm
    omega
  · rw [output_size]
    have hn : Fintype.card (Node k) ≤ 3*beta k := (vertex_count k).trans_le (Nat.sub_le _ _)
    calc
      _ ≤ C * (3*beta k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
      _ = 9*C*(beta k)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold k; omega) (by unfold beta; positivity)
end GreedyShortcuts.Batch
