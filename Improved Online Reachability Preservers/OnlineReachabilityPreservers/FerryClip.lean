import OnlineReachabilityPreservers.FerryDual

/-! Normalize tight assignments to integer levels in a bounded interval. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {α : Type*}

inductive Bid (S T : α → Prop) (N : α → α → Prop) (H : ℕ) : α → α → ℤ → Prop
  | idle (x : α) : Bid S T N H x x 0
  | step {x y} (h : N x y) : Bid S T N H x y (-1)
  | close {x y} (t : T x) (s : S y) : Bid S T N H x y H

variable {S T : α → Prop} {N : α → α → Prop} {H : ℕ}

structure Levels (S T : α → Prop) (N : α → α → Prop) (H : ℕ) (u v : α → ℕ) : Prop where
  valid : ∀ x, u x ≤ v x
  cap : ∀ x, v x ≤ H
  source : ∀ x, S x → u x = 0
  sink : ∀ x, T x → v x = H
  near : ∀ x y, N x y → u y ≤ v x + 1

variable [Fintype α]

theorem clipped (someS : ∃ x, S x) (N : α → α → Prop) (T : α → Prop) (H : ℕ) :
    ∃ u v, Levels S T N H u v ∧
      Optimal (Bid S T N H) (fun x => (u x : ℤ)) (fun x => (v x : ℤ)) := by
  classical
  obtain ⟨a,b,o⟩ := minimum (w := Bid S T N H) Bid.idle H
    (by intro x y t e; cases e <;> omega)
  obtain ⟨z,hz⟩ := someS
  obtain ⟨y,hy,greatest⟩ := exists_max_image (univ.filter S) a
    ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  let clip (i : ℤ) := min H (i - a y).toNat
  have ab (x) : a x ≤ b x := by simpa using o.1 x x 0 (.idle _)
  have base (x) (hx : S x) := greatest x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have top (x) (hx : T x) := o.1 x y H (.close hx (mem_filter.mp hy).2)
  let u (x) := clip (a x)
  let v (x) := clip (b x)
  have lim : Levels S T N H u v := by
    constructor
    · intro x
      have := ab x
      dsimp [u,v,clip];omega
    · intro x; exact min_le_left ..
    · intro x hx; have := base x hx; dsimp [u,clip];omega
    · intro x hx
      have := top x hx
      dsimp [v,clip];omega
    · intro x j e
      have := o.1 x j (-1) (.step e)
      dsimp [u,v,clip];omega
  refine ⟨u,v,lim,?_,?_⟩
  · intro x j t e;dsimp only
    cases e with
    | idle => have := lim.valid x;omega
    | step h => have := lim.near x j h;omega
    | close t s => rw [lim.source _ s,lim.sink _ t];simp
  · intro f g ok
    apply le_trans _ (o.2 f g ok)
    apply sum_le_sum
    intro x _
    have := ab x
    dsimp [u,v,clip];omega

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
