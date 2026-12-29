import VFTEmulators.Reduction
namespace VFTEmulators
open Finset
noncomputable section
variable {I B : Type*} {ρ : I → ℕ} {G : Graph B} {w : Sym2 B → ℕ}
    {p q l r : List I} {e : I} {k : ℕ}

/-- Adjacent ranks seen from the end of the reversed edge word. -/
def Zig (ρ : I → ℕ) (p : List I) :=
  ∀ (l : List I) (a b : I) (r : List I), p = l ++ a :: b :: r →
    compares (r.length+2) (ρ b) (ρ a)

theorem alternating_zig {x : B} {first : Sym2 B} {t : List (Sym2 B)}
    (h : Alternates G w k first x t) : Zig w t := by
  induction h with
  | one h =>
    intro l a b r eq
    have len := congrArg List.length eq
    simp only [List.length_cons,List.length_nil,List.length_append] at len
    omega
  | @more j f last x y s path _ _ step ih =>
    intro l a b r eq
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have len := (alternating_info path).1
      rw [List.length_cons] at len
      rw [show s.length+2 = j+1 by omega]
      exact step
    | cons i l =>
      exact ih l a b r (List.cons.inj eq).2

theorem Zig.position (h : Zig ρ (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e)
    (big : 2 ≤ (l ++ e :: r).length) : r.length % 2 = 1 := by
  cases r with
  | cons a r =>
    have step := h l e a r rfl
    have le := top a (by simp)
    unfold compares at step
    split at step
    · rw [List.length_cons]; omega
    omega
  | nil =>
    cases l using List.reverseRecOn with
    | nil => simp at big
    | append_singleton q a =>
      have step := h q a e [] (by simp)
      have le := top a (by simp)
      simp [compares] at step
      omega

theorem Zig.left (h : Zig ρ (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e) : Zig ρ l := by
  intro u a b v eq
  have odd := h.position top (by rw [eq]; simp; omega)
  have step := h u a b (v ++ e :: r) (by rw [eq]; simp)
  unfold compares at *
  rw [show ((v ++ e :: r).length+2)%2 = (v.length+2)%2 by
    rw [List.length_append,List.length_cons]
    omega] at step
  exact step

theorem Zig.right (h : Zig ρ (l ++ e :: r)) : Zig ρ r := by
  intro u a b v eq
  exact h (l ++ e :: u) a b v (by rw [eq]; simp)

theorem piece_zig (h : Zig ρ p) (pc : Piece ρ p q) : Zig ρ q := by
  induction pc with
  | root => exact h
  | left _ top ih => exact ih.left top
  | right _ _ ih => exact ih.right

theorem zig_slots (τ : ℕ) (h : Zig ρ (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e)
    (big : 2 ≤ (l ++ e :: r).length) :
    τ^(l.length/2) * τ^(r.length/2) = τ^((l ++ e :: r).length/2 - 1) := by
  have odd := h.position top big
  rw [← pow_add]
  congr 1
  rw [List.length_append,List.length_cons]
  omega

end
end VFTEmulators
