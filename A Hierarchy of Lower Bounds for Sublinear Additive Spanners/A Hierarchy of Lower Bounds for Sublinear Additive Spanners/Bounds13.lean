import System13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ}

theorem System.residual {a : ℕ} (T : System G S (K+1) R γ) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K)
    (slope : ℓ*(ℓ-3)*comp ℓ γ K ≤ a*ℓ^K)
    (w : Walk G.adj x y d) (hd : d ≤ ℓ^(K+1)) :
    ∃ e, Near S x y (d+e) ∧
      ℓ*(ℓ-3)*e ≤ a*d + 4*(ℓ+2)*γ*ℓ^(K+1) := by
  let q := d / ℓ^K
  let C := comp ℓ γ K
  let I := incl ℓ γ K
  have hq : q*ℓ^K ≤ d := Nat.div_mul_le_self _ _
  have hq' : d ≤ (q+1)*ℓ^K := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have hsmall : 2 ≤ ℓ := by omega
  have di := dominate ℓ γ K
  have p : Near S x y (d+(q*C+max C (4*I))) := by
    rcases intervals (T.locality hsmall hr hg K hk (by omega)) (q+1) w hq' with p|p
    · apply p.weaken
      have := Nat.mul_le_mul_left q di.1
      rw [Nat.succ_mul]
      unfold C comp at *
      omega
    have hcut := (cutoff hsmall hg 0 K).trans (Nat.pow_le_pow_left
      (show ℓ+2*γ+0 ≤ R+2*γ by omega) (K+1))
    rcases resolve T.sub (T.forest (K+2) (by omega) le_rfl)
        (T.bridge (K+1) (by omega) le_rfl) p (by omega) with s|⟨⟨a,g,_⟩,_⟩
    · apply s.weaken
      simp only [Nat.add_sub_cancel,add_zero]
      have := Nat.mul_le_mul_left q di.1
      unfold C I comp incl at *;omega
    · rw [T.top] at g;contradiction
  have u : ℓ*(ℓ-3)*(q*C) ≤ a*d := by
    have h := Nat.mul_le_mul_left q slope
    unfold C
    linarith only [h,Nat.mul_le_mul_left a hq]
  have v : (ℓ-3)*max C (4*I) ≤ 4*(ℓ+2)*γ*ℓ^K := by
    rcases max_choice C (4*I) with e|e <;> rw [e]
    · exact (comp_bound hg hl K).1
    · unfold I; linarith only [inc_bound hg hl K]
  refine ⟨_,p,?_⟩
  rw [pow_succ]
  linarith only [u,Nat.mul_le_mul_left ℓ v]

theorem System.globalBound (T : System G S (K+1) R γ) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K) :
    Affine G S (ℓ*(ℓ-3)) ((4*(K+1)+2)*(ℓ+2)*γ) (4*(ℓ+2)*γ*ℓ^(K+1)) := by
  apply concat (show 0 < ℓ^(K+1) by positivity)
  · intro x y w
    exact ⟨_,T.stretch (by omega : 2 ≤ ℓ) hr hg (by omega) w le_rfl,(comp_bound hg hl (K+1)).2⟩
  · intro x y d w h
    obtain ⟨e,p,g⟩ := T.residual hg hl hr hk (comp_bound hg hl K).2 w h
    exact ⟨e,p, by linarith only [g,Nat.zero_le ((ℓ+2)*γ*d)]⟩
end Walk13
end
