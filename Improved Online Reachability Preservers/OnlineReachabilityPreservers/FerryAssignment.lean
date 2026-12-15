import OnlineReachabilityPreservers.FerryClip

/-! Tight assignments pay at most one height per closing edge. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {α : Type*} [Fintype α] {S T : α → Prop} {N : α → α → Prop} {H : ℕ}
  {u v : α → ℕ} {f : Equiv.Perm α} {W : Finset α}

structure Assignment (S T : α → Prop) (N : α → α → Prop) (H : ℕ) (u v : α → ℕ)
    (f : Equiv.Perm α) (W : Finset α) : Prop extends Levels S T N H u v where
  wrap : ∀ x ∈ W, T x ∧ S (f x)
  next : ∀ x ∉ W, f x = x ∨ N x (f x) ∧ v x < u (f x)
  pay : ∑ x, (v x - u x) ≤ W.card * H

theorem assignment (someS : ∃ x, S x) (N : α → α → Prop) (T : α → Prop) (H : ℕ) :
    ∃ u v f W, Assignment S T N H u v f W := by
  classical
  obtain ⟨u,v,lim,o⟩ := clipped someS N T H
  obtain ⟨f,tight⟩ := o.matching
  let W := univ.filter fun x => T x ∧ S (f x)
  have step (x : α) : (x ∈ W ∧ (v x : ℤ) = u (f x) + (H : ℤ)) ∨
      (f x = x ∧ v x = u (f x)) ∨ (N x (f x) ∧ v x + 1 = u (f x)) := by
    obtain ⟨t,e,eq⟩ := tight x
    dsimp only at eq
    generalize hy : f x = y at e eq ⊢
    cases e with
    | idle => exact .inr (.inl ⟨rfl,by omega⟩)
    | step h => exact .inr (.inr ⟨h,by omega⟩)
    | close t s => exact .inl ⟨mem_filter.mpr ⟨mem_univ _,t,hy.symm ▸ s⟩,eq.symm⟩
  refine ⟨u,v,f,W,lim,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · intro x hx
    rcases step x with h|h|h
    · exact (hx h.1).elim
    · exact .inl h.1
    · exact .inr ⟨h.1,h.2.le⟩
  · have le : ∑ x, ((v x : ℤ) - u (f x)) ≤ ∑ x : α, if x ∈ W then (H : ℤ) else 0 := by
      apply sum_le_sum
      intro x _
      rcases step x with ⟨m,h⟩|⟨_,h⟩|⟨_,h⟩
      · rw [ite_eq_left m];omega
      · split <;> omega
      · split <;> omega
    rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (u i : ℤ))] at le
    have rhs : ∑ x : α, (if x ∈ W then (H : ℤ) else 0) = (W.card : ℤ) * H := by simp
    rw [rhs,← sum_sub_distrib] at le
    have cast : (↑(∑ x, (v x - u x)) : ℤ) = ∑ x, ((v x : ℤ) - u x) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun x _ => Nat.cast_sub (lim.valid x)
    rw [← cast] at le
    exact_mod_cast le

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
