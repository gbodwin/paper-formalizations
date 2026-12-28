import RestorableShortestPaths.DelayTail
import Mathlib.Data.Fintype.CardEmbedding

/-! # A load bound using only k-way independence

Count ordered tuples of k distinct active jobs twice. Each overloaded
draw contributes at least (2k)^k such tuples. The sum of their expected
counts is bounded by the kth power of the total expected load.
-/

namespace RestorableShortestPaths.Schedule.Moment

variable {S : Type*} [Fintype S] [DecidableEq S] {m k Q : Nat}

def marks (A : Fin m → Finset S) (s : S) := Finset.univ.filter fun i => s ∈ A i

def allMarked (A : Fin m → Finset S) (i : Fin k → Fin m) : Finset S :=
  Finset.univ.filter (fun s => Function.Injective i ∧ ∀ j, s ∈ A (i j))

def tuples (A : Fin m → Finset S) (s : S) : Finset (Fin k → Fin m) :=
  Finset.univ.filter (fun i => Function.Injective i ∧ ∀ j, s ∈ A (i j))

omit [Fintype S] in
theorem many (A : Fin m → Finset S) (s : S) (h : 3*k ≤ (marks A s).card) :
    (2*k)^k ≤ (tuples (k := k) A s).card := by
  classical
  let T := marks A s
  let f (i : Fin k ↪ ↥T) : Fin k → Fin m := fun j => (i j).val
  have hi : Function.Injective f := by
    intro i j he
    ext x
    exact congrArg Fin.val (congrFun he x)
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin k ↪ ↥T)), f i ∈ tuples A s := by
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.val_injective.comp i.injective,
      fun j => (Finset.mem_filter.mp (i j).property).2⟩
  have he := Finset.card_le_card_of_injOn f ht hi.injOn
  simp only [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin] at he
  exact (Nat.pow_le_pow_left (show 2*k ≤ T.card+1-k by change 3*k ≤ T.card at h;omega) k).trans
    ((Nat.pow_sub_le_descFactorial T.card k).trans he)

theorem tail (A : Fin m → Finset S) (w : Fin m → Nat) (hk : 0 < k) (hQ : 0 < Q)
    (hw : ∑ i, w i ≤ k*Q) (hj : ∀ i : Fin k → Fin m, Function.Injective i →
      (allMarked A i).card * Q^k ≤ Fintype.card S * ∏ j, w (i j)) :
    (Finset.univ.filter (fun s => 3*k ≤ (marks A s).card)).card * 2^k ≤ Fintype.card S := by
  classical
  let B := Finset.univ.filter (fun s => 3*k ≤ (marks A s).card)
  have heq : ∑ s, (tuples (k := k) A s).card = ∑ i : Fin k → Fin m, (allMarked A i).card := by
    simp only [tuples,allMarked,Finset.card_filter]
    exact Finset.sum_comm
  have h₁ : B.card*(2*k)^k ≤ ∑ i : Fin k → Fin m, (allMarked A i).card := by
    rw [← heq]
    calc
      _ = ∑ _ ∈ B, (2*k)^k := by simp
      _ ≤ ∑ s ∈ B, (tuples (k := k) A s).card := Finset.sum_le_sum
        fun s hs => many A s (Finset.mem_filter.mp hs).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h₂ : (∑ i : Fin k → Fin m, (allMarked A i).card)*Q^k ≤ Fintype.card S*(k*Q)^k := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i : Fin k → Fin m, Fintype.card S*∏ j, w (i j) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases ha : Function.Injective i
        · exact hj i ha
        · simp [allMarked,ha]
      _ = Fintype.card S*(∑ i, w i)^k := by rw [← Finset.mul_sum,← Fintype.sum_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
  have hh := (Nat.mul_le_mul_right (Q^k) h₁).trans h₂
  rw [Nat.mul_pow 2 k,Nat.mul_pow k Q] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k^k*Q^k by positivity)
  calc
    _ = B.card*(2^k*k^k)*Q^k := by ring
    _ ≤ _ := hh

end RestorableShortestPaths.Schedule.Moment
