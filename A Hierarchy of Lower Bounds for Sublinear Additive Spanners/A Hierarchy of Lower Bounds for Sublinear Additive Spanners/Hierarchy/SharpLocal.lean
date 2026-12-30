import Hierarchy.TwoEnds
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {ℓ K R n i : ℕ}

namespace Peel

/-- Count complete routes beginning with the two-ended walk estimate.
Indices zero and one are supplied separately by Layers. -/
def cost (ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | 2 => 8*ℓ+23
  | k+3 => ℓ * cost ℓ (k+2) + 4 * incl ℓ 1 (k+2)

theorem cost_bound (hl : 4 ≤ ℓ) (hi : 2 ≤ i) :
    ℓ*(ℓ-3)*cost ℓ i ≤ 4*i*(ℓ+2)*ℓ^i := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [cost]
    have t : (ℓ-3)*(8*ℓ+23) ≤ 8*(ℓ+2)*ℓ := by
      nlinarith [show (ℓ-3)+3=ℓ by omega]
    linarith only [Nat.mul_le_mul_left ℓ t]
  | succ i hi ih =>
    have e : cost ℓ (i+1) = ℓ*cost ℓ i + 4*incl ℓ 1 i := by
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [cost]
    rw [e,pow_succ]
    linarith only [Nat.mul_le_mul_left ℓ ih,
      Nat.mul_le_mul_left ℓ (inc_bound (by decide : 0 < 1) hl i)]

end Peel

theorem Layers.sharpLocal (T : Layers G S K R 1 2) (hl : 4 ≤ ℓ) (hr : ℓ ≤ R)
    (hi : 2 ≤ i) (hK : i ≤ K) :
    Local G S (T.centers (i+1)) (ℓ^i) (Peel.cost ℓ i) (incl ℓ 1 i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    intro x y n w hn
    rcases T.twoEnds hK hr w hn (Peel.start hn) with h|⟨l,r⟩
    · exact Or.inl h
    have e : incl ℓ 1 2 = ℓ^2+3*(ℓ+5) := by
      norm_num [incl,incomplete,margin]
    exact Or.inr ⟨l.more (by rw [e];omega),r.more (by rw [e];omega)⟩
  | succ i hi ih =>
    intro x y n w hn
    have e : Peel.cost ℓ (i+1) = ℓ*Peel.cost ℓ i + 4*incl ℓ 1 i := by
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [Peel.cost]
    rw [e]
    have ht := cutoff (by omega : 2 ≤ ℓ) (by decide : 0 < 1) 2 i
    have cut : n+2*incl ℓ 1 i ≤ (R+2*1+2)^(i+1) :=
      (Nat.add_le_add_right hn _).trans (ht.trans (Nat.pow_le_pow_left (by omega) _))
    rcases intervals (ih (by omega)) ℓ w (by rw [← pow_succ'];exact hn) with g|g
    · exact Or.inl (g.weaken (by omega))
    rcases resolve T.sub (T.forest (i+1+1) (by omega) (by omega))
      (T.bridge (i+1) (by omega) hK) g cut with d|⟨l,r⟩
    · have a : extra 1 (i+1) = 0 := by simp [extra,show i ≠ 0 by omega]
      have := Nat.mul_le_mul_right (Peel.cost ℓ i) (Nat.sub_le ℓ 1)
      exact Or.inl (d.weaken (by omega))
    have a : n+3*incl ℓ 1 i+margin 2 (i+1) ≤ incl ℓ 1 (i+1) := by
      unfold incl
      rw [incomplete,show 2*1=2 by decide];omega
    exact Or.inr ⟨l.more a,r.more a⟩

theorem Layers.sharpBlock (T : Layers G S K R 1 2) (hk : 2 ≤ K) (hl : 4 ≤ ℓ)
    (hr : ℓ ≤ R) (w : Walk G.adj x y n) (hn : n ≤ ℓ^K) :
    Near S x y (n+Peel.cost ℓ K) := by
  rcases T.sharpLocal hl hr hk le_rfl _ _ _ w hn with h|⟨⟨a,h,_⟩,_⟩
  · exact h
  rw [T.top] at h
  contradiction

theorem Layers.sharpAffine (T : Layers G S K R 1 2) (hk : 2 ≤ K) (hl : 4 ≤ ℓ)
    (hr : ℓ ≤ R) :
    Affine G S (ℓ*(ℓ-3)) (4*K*(ℓ+2)) (4*K*(ℓ+2)*ℓ^K) := by
  apply concat (p := ℓ^K) (by positivity)
  · exact fun _ _ w => ⟨_,T.sharpBlock hk hl hr w le_rfl,Peel.cost_bound hl hk⟩
  · intro a b d w hd
    exact ⟨_,T.sharpBlock hk hl hr w hd,(Peel.cost_bound hl hk).trans (Nat.le_add_left _ _)⟩
end Hierarchy.Upper
