import Window30
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary
variable {V : Type} {G S : Graph V} {E D : Edges V}
  {A B : Set V} {x y : V} {K R L ℓ C I n : ℕ}

structure Truncated (G S : Graph V) (K R : ℕ) where
  sets : ℕ → Set V
  sub : ∀ x y, S.adj x y → G.adj x y
  zero : sets 0 = Set.univ
  pivot : ∀ i ≤ K, Pivot G S (sets (i+1)) ((R+2)^i)
  bridge : ∀ i ≤ K, Join G S (sets i) (sets (i+1)) ((R+2)^i) 0 0
  top : sets (K+1) = ∅

theorem inc (ℓ i : ℕ) : incomplete ℓ 1 0 i ≤ incl ℓ 1 i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    unfold incl at *
    rw [incomplete,incomplete]
    unfold margin;split <;> omega

variable (T : Truncated G S K R)
theorem Truncated.locality (hl : 5≤ℓ) (hr : ℓ≤R) (i : ℕ) (hi : i≤K) :
    Local G S (T.sets (i+1)) (ℓ^i) (comp ℓ 1 i) (incomplete ℓ 1 0 i) := by
  induction i with
  | zero =>
    intro x y n w h
    have a := T.bridge 0 (Nat.zero_le K)
    rw [T.zero,pow_zero] at a
    rw [pow_zero] at h
    rcases a x trivial y trivial n h ⟨_,w,le_rfl⟩ with g|⟨j,k⟩
    · exact Or.inl g
    have u : n+0 ≤ (R+2)^0 := by simpa
    exact Or.inr ⟨(T.pivot _ (Nat.zero_le _) _ u x j).more h,
      (T.pivot _ (Nat.zero_le _) _ u y k).more h⟩
  | succ i ih =>
    intro x y n w hn
    have hcut : ℓ^(i+1)+2*incomplete ℓ 1 0 i ≤ (R+2)^(i+1) :=
      (cutoff (show 2≤ℓ by omega) (show 0<1 by decide) 0 i).trans
        (Nat.pow_le_pow_left (by omega) _)
    have room : comp ℓ 1 i=0 ∨ n+3*incomplete ℓ 1 0 i≤(R+2)^(i+1) := by
      cases i with
      | zero => exact .inl rfl
      | succ i =>
        exact .inr ((Nat.add_le_add_right hn _).trans
          ((pivotRoom hl i).trans (Nat.pow_le_pow_left (by omega) _)))
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) ℓ w hn with h|h
    · exact Or.inl (h.weaken (Nat.add_le_add_left (le_max_left _ _) _))
    rw [← pow_succ'] at hn
    rcases closeGap T.sub (T.pivot _ hi) (T.bridge _ hi) h (by omega) room with p|⟨a,b⟩
    · have m := inc ℓ i
      unfold incl at m
      unfold comp at *
      rw [complete]
      exact Or.inl (p.weaken (by omega))
    rw [incomplete]
    exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

include T in
theorem Truncated.exactRange (hl : 5≤ℓ) (hr : ℓ≤R) (w : Walk G.adj x y n) (h : n≤ℓ^K) :
    Near S x y (n+comp ℓ 1 K) := by
  rcases T.locality hl hr K le_rfl x y n w h with p|⟨⟨_,m,_⟩,_⟩
  · exact p
  rw [T.top] at m; contradiction

end Preliminary
end
