import ReachabilityPreservers.Existence

namespace ReachabilityPreservers.Run
open FM
variable {A I : Type*}

/-- A linear functional over row labels. Evaluating on an indicator
reads the corresponding accumulated multiplier. -/
abbrev Trace (A : Type*) := (A → ℚ) → ℚ

inductive Lin (L : List A) : Trace A → Prop where
  | zero : Lin L (fun _ => 0)
  | atom (a) : a ∈ L → Lin L (fun k => k a)
  | plus {x y} : Lin L x → Lin L y → Lin L (fun k => x k + y k)
  | scale {x} (c : ℚ) : 0 ≤ c → Lin L x → Lin L (fun k => c*x k)

namespace Lin
variable {L : List A} {z : Trace A}
theorem nn (h : Lin L z) {f} (p : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ z f := by
  induction h with
  | zero => exact le_rfl
  | atom a m => exact p a m
  | plus _ _ i j => exact add_nonneg i j
  | scale _ l _ i => exact mul_nonneg l i

theorem ext (h : Lin L z) {f g} (p : ∀ a ∈ L, f a = g a) : z f = z g := by
  induction h with
  | zero => rfl
  | atom a m => exact p a m
  | plus _ _ i j => dsimp only; rw [i,j]
  | scale _ _ _ i => dsimp only; rw [i]

theorem add (h : Lin L z) (f g) : z (fun a => f a + g a) = z f + z g := by
  induction h with
  | zero => simp
  | atom => rfl
  | plus _ _ i j => dsimp only; rw [i,j]; ring
  | scale _ _ _ i => dsimp only; rw [i]; ring

theorem sub (h : Lin L z) (f g) : z (fun a => f a - g a) = z f - z g := by
  induction h with
  | zero => simp
  | atom => rfl
  | plus _ _ i j => dsimp only; rw [i,j]; ring
  | scale _ _ _ i => dsimp only; rw [i]; ring

theorem mul (h : Lin L z) (f : A → ℚ) (c : ℚ) : z (fun a => f a*c) = z f*c := by
  induction h with
  | zero => simp
  | atom => rfl
  | plus _ _ i j => dsimp only; rw [i,j]; ring
  | scale _ _ _ i => dsimp only; rw [i]; ring

theorem sum (h : Lin L z) (s : Finset I) (f : A → I → ℚ) :
    z (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, z (fun a => f a i) := by
  induction h with
  | zero => simp
  | atom => rfl
  | plus _ _ i j => dsimp only; rw [i,j,Finset.sum_add_distrib]
  | scale _ _ _ i => dsimp only; rw [i,Finset.mul_sum]
end Lin

/-- First maximizer in list order, retaining the actual input. -/
def best (f : A → ℚ) : List A → Option A
  | [] => none
  | a::s => match best f s with
    | none => some a
    | some b => if f a < f b then some b else some a

theorem best_spec (f : A → ℚ) (s : List A) :
    match best f s with
    | none => s = []
    | some a => a ∈ s ∧ ∀ b ∈ s, f b ≤ f a := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases e : best f s with
    | none =>
      rw [e] at ih
      change s = [] at ih
      simp [best,ih]
    | some b =>
      rw [e] at ih
      change b ∈ s ∧ ∀ c ∈ s, f c ≤ f b at ih
      rw [best,e]
      by_cases g : f a < f b
      · simp only [g,↓reduceIte,List.forall_mem_cons]
        exact ⟨List.mem_cons_of_mem _ ih.1,g.le,ih.2⟩
      simp only [g,↓reduceIte,List.forall_mem_cons]
      exact ⟨List.mem_cons_self,le_rfl,fun c m => (ih.2 c m).trans (not_lt.mp g)⟩

theorem empty {f : A → ℚ} {s} (h : best f s = none) : s = [] := by
  have b := best_spec f s
  rw [h] at b
  exact b

theorem maximum {f : A → ℚ} {s a} (h : best f s = some a) :
    a ∈ s ∧ ∀ b ∈ s, f b ≤ f a := by
  have b := best_spec f s
  rw [h] at b
  exact b

end ReachabilityPreservers.Run
