import Hierarchy.EmuBuild
set_option autoImplicit false
namespace Hierarchy.Upper.Emulator
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {x y : V} {D : Edges V} {d ℓ K γ : ℕ}

theorem Plan.residual (T : Plan G D (K+1) γ) (hg : 0 < γ)
    (hl : 4 ≤ ℓ)
    (w : Walk G.adj x y d) :
    ∃ e, Route G D x y (d+e) ∧
      ℓ*(ℓ-3)*e ≤ (4*K+2)*(ℓ+2)*γ*d + 4*(ℓ+2)*γ*ℓ^(K+1) := by
  let q := d / ℓ^K
  let C := comp ℓ γ K
  let I := incl ℓ γ K
  have hq : q*ℓ^K ≤ d := Nat.div_mul_le_self _ _
  have hq' : d ≤ (q+1)*ℓ^K := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le

  have p : Route G D x y (d+(q*C+max C (4*I))) := by
    rcases intervals (T.locality ℓ K (by omega)) (q+1) w hq' with p|p
    · apply p.weaken
      rw [Nat.succ_mul]; unfold C comp;omega
    rcases T.resolve (by omega) le_rfl p with s|⟨⟨a,g,_⟩,_⟩
    · apply s.weaken
      simp only [Nat.add_sub_cancel]
      unfold C I comp incl;omega
    · rw [T.top] at g;contradiction
  have u : ℓ*(ℓ-3)*(q*C) ≤ (4*K+2)*(ℓ+2)*γ*d := by
    have h := Nat.mul_le_mul_left q (comp_bound hg hl K).2
    unfold C
    linarith only [h,Nat.mul_le_mul_left ((4*K+2)*(ℓ+2)*γ) hq]
  have v : (ℓ-3)*max C (4*I) ≤ 4*(ℓ+2)*γ*ℓ^K := by
    rcases max_choice C (4*I) with e|e <;> rw [e]
    · exact (comp_bound hg hl K).1
    · unfold I; linarith only [inc_bound hg hl K]
  refine ⟨_,p,?_⟩
  rw [pow_succ]
  linarith only [u,Nat.mul_le_mul_left ℓ v]


theorem Plan.ratio (T : Plan G D K γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (hl : 4 ≤ ℓ) (w : Walk G.adj x y d) (hd : ℓ^K ≤ d) :
    ∃ e, Route G D x y (d+e) ∧ ℓ*e ≤ 30*K*γ*d := by
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨e,p,he⟩ := T.residual hg hl w
    have h : ℓ*(ℓ-3)*e ≤ (4*(k+1)+2)*(ℓ+2)*γ*d := by
      linarith only [he,Nat.mul_le_mul_left (4*(ℓ+2)*γ) hd]
    have c : (4*(k+1)+2)*(ℓ+2) ≤ (ℓ-3)*(30*(k+1)) := by
      apply (Nat.mul_le_mul (show 4*(k+1)+2 ≤ 5*(k+1) by omega)
        (show ℓ+2 ≤ 6*(ℓ-3) by omega)).trans
      exact le_of_eq (by ring)
    refine ⟨e,p,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < ℓ-3 by omega)
    linarith only [h,Nat.mul_le_mul_right (γ*d) c]

theorem Plan.localBound (T : Plan G D K γ) (hg : 0 < γ) (w : Walk G.adj x y d)
    (hd : d ≤ 4^K) : Route G D x y (d+24*γ*4^K) := by
  rcases T.locality 4 K le_rfl _ _ _ w hd with p|⟨⟨a,g,_⟩,_⟩
  · apply p.weaken
    have h := (comp_bound hg (by decide : 4 ≤ 4) K).1
    norm_num at h
    omega
  · rw [T.top] at g;contradiction

end
end Hierarchy.Upper.Emulator
