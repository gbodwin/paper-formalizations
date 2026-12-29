import Spanning.PoolMass
import Mathlib.Data.Fintype.Pi

namespace Spanning.Lower.Exposure
open Finset
variable {X : Type} {b : ℕ}

def boards (S : Finset X) (b : ℕ) := Fintype.piFinset (fun _ : Fin b => S)

theorem boards_live {S : Finset X} (m : S.Nonempty) (b : ℕ) : (boards S b).Nonempty := by
  obtain ⟨x,t⟩ := m
  exact ⟨fun _ => x,Fintype.mem_piFinset.mpr (fun _ => t)⟩

def refresh (j : Fin b) (p : (Fin b → X) × X) := (Function.update p.1 j p.2,p.1 j)

theorem refresh_involutive (j : Fin b) : Function.Involutive (refresh (X := X) j) := by
  intro p
  simp [refresh]

theorem refresh_mem (S : Finset X) (j : Fin b) {p : (Fin b → X) × X}
    (m : p ∈ boards S b ×ˢ S) : refresh j p ∈ boards S b ×ˢ S := by
  obtain ⟨u,v⟩ := mem_product.mp m
  have h := Fintype.mem_piFinset.mp u
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,h j⟩
  intro i
  change Function.update p.1 j p.2 i ∈ S
  by_cases t : i = j
  · rwa [t,Function.update_self]
  rw [Function.update_of_ne t]
  exact h i

/-- Redraw one block. Exchange its old value and the extra sample by an
involution, leaving all other blocks untouched. -/
theorem resample (S : Finset X) (j : Fin b) (f : (Fin b → X) → ℕ) :
    (∑ x ∈ boards S b, ∑ w ∈ S, f (Function.update x j w)) =
      S.card * ∑ x ∈ boards S b, f x := by
  have e : (∑ p ∈ boards S b ×ˢ S, f (refresh j p).1) =
      ∑ p ∈ boards S b ×ˢ S, f p.1 := by
    apply sum_equiv (show Equiv.Perm ((Fin b → X) × X) from
      ⟨refresh j,refresh j,refresh_involutive j,refresh_involutive j⟩)
    · intro p
      refine ⟨refresh_mem S j,fun m => ?_⟩
      have k := refresh_mem S j (p := refresh j p) m
      rwa [refresh_involutive j p] at k
    · intro p _
      rfl
  rw [sum_product,sum_product] at e
  simpa only [refresh,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] using e

theorem average_redraw (S : Finset X) (live : S.Nonempty) (j : Fin b)
    (f loss : (Fin b → X) → ℕ) (c : ℕ)
    (each : ∀ x ∈ boards S b, c*S.card ≤
      2*(∑ w ∈ S, f (Function.update x j w))+2*loss x*S.card) :
    (boards S b).card*c ≤ 2*(∑ x ∈ boards S b, f x)+2*(∑ x ∈ boards S b, loss x) := by
  have g := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← mul_sum,resample,
    ← sum_mul,← mul_sum] at g
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr live)
  linarith

end Spanning.Lower.Exposure
