import BodwinFlics.EndpointCount
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! The global product experiment in §2.2. Every endpoint incidence is
chosen independently. Restricting to a cycle with distinct incidences
gives a uniform tuple, even when different cycles overlap. -/
namespace BodwinFlics
open Finset
variable {I : Type*} {L b k c s : ℕ}

/-- Pick the two incidences used at each cluster of an oriented cycle. -/
def observe (j : Fin L × Bool ↪ I) (ω : I → Fin b) : Endpoints L b :=
  fun i => (ω (j (i,false)), ω (j (i,true)))

def flatten (x : Endpoints L b) (t : Fin L × Bool) : Fin b :=
  if t.2 then (x t.1).2 else (x t.1).1

noncomputable def swapLocal (j : Fin L × Bool ↪ I)
    (y : (I → Fin b) × Endpoints L b) : (I → Fin b) × Endpoints L b :=
  (Function.extend j (flatten y.2) y.1, observe j y.1)

theorem swapLocal_involutive (j : Fin L × Bool ↪ I) :
    Function.Involutive (swapLocal (b := b) j) := by
  intro y
  apply Prod.ext
  · funext i
    dsimp only [swapLocal]
    by_cases h : ∃ x, j x = i
    · obtain ⟨⟨a,u⟩,rfl⟩ := h
      rw [j.injective.extend_apply]
      cases u <;> rfl
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
  · funext i
    simp only [swapLocal, observe, j.injective.extend_apply]
    rfl

variable [Fintype I] [DecidableEq I]

def tested (j : Fin L × Bool ↪ I) (E : Finset (Endpoints L b)) :=
  (univ : Finset (I → Fin b)).filter (fun ω => observe j ω ∈ E)

/-- The involution swaps the chosen incidence coordinates with an
independent tuple. Cross multiplication keeps empty events exact. -/
theorem restriction_count (j : Fin L × Bool ↪ I) (E : Finset (Endpoints L b)) :
    (tested j E).card * Fintype.card (Endpoints L b) =
      Fintype.card (I → Fin b) * E.card := by
  let A := tested j E ×ˢ (univ : Finset (Endpoints L b))
  let B := (univ : Finset (I → Fin b)) ×ˢ E
  have spec (y : (I → Fin b) × Endpoints L b) : y ∈ A ↔ swapLocal j y ∈ B := by
    simp only [A,B,mem_product,tested,swapLocal,mem_filter,mem_univ,true_and,and_true]
  have hinv := swapLocal_involutive (b := b) j
  have hc : A.card = B.card := by
    apply le_antisymm
    · exact card_le_card_of_injOn (swapLocal j) (fun y h => (spec y).mp h) hinv.injective.injOn
    · apply card_le_card_of_injOn (swapLocal j) _ hinv.injective.injOn
      intro y h
      exact (spec _).mpr (by rw [hinv y]; exact h)
  simpa only [A,B,card_product,card_univ] using hc

/-- The same factorial bound as Lemma 13 in the full experiment. -/
theorem lemma13_global (hk : 1 ≤ k) (hs : 1 ≤ s)
    (j : Fin (2*k+2*c) × Bool ↪ I) :
    (tested j (badAssignments k c s)).card * ((2*k+2*c).factorial * s^(2*k+2*c)) ≤
      Fintype.card (I → Fin (k*s)) * 8^(2*k+2*c) := by
  let L := 2*k+2*c
  let E := badAssignments k c s
  let Ω := I → Fin (k*s)
  let A := Fintype.card (Endpoints L (k*s))
  have hA : 0 < A := by
    simp only [A,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
    positivity
  apply Nat.le_of_mul_le_mul_left _ hA
  calc
    _ = ((tested j E).card * A) * L.factorial * s^L := by ring
    _ = (Fintype.card Ω * E.card) * L.factorial * s^L := by rw [restriction_count]
    _ = Fintype.card Ω * (E.card * L.factorial * s^L) := by ring
    _ ≤ Fintype.card Ω * (8^L * A) := Nat.mul_le_mul_left _ (lemma13 k c s hs)
    _ = _ := by ring

/-- Lemma 14 for a finite collection C of candidate cycles through a
particular edge. The input inequality is the exact factorial cutoff,
before §2.3 replaces the factorial root by its order in k. -/
theorem lemma14_count {C : Type*} [Fintype C] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (j : C → (Fin (2*k+2*c) × Bool ↪ I))
    (hcut : 4^(c+1) * Fintype.card C * 8^(2*k+2*c) ≤
      (2*k+2*c).factorial * s^(2*k+2*c)) :
    4^(c+1) * (∑ a, (tested (j a) (badAssignments k c s)).card) ≤
      Fintype.card (I → Fin (k*s)) := by
  let L := 2*k+2*c
  let Ω := I → Fin (k*s)
  let P := L.factorial * s^L
  let S := ∑ a, (tested (j a) (badAssignments k c s)).card
  have hP : 0 < P := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  have hS : S * P ≤ Fintype.card C * (Fintype.card Ω * 8^L) := by
    unfold S
    rw [sum_mul]
    have h := sum_le_sum (s := (univ : Finset C)) fun a _ => lemma13_global hk hs (j a)
    simpa [P, L, Ω] using h
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ = 4^(c+1) * (S * P) := by ring
    _ ≤ 4^(c+1) * (Fintype.card C * (Fintype.card Ω * 8^L)) := Nat.mul_le_mul_left _ hS
    _ = (4^(c+1) * Fintype.card C * 8^L) * Fintype.card Ω := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hcut

end BodwinFlics
