import Hierarchy.Recurrence
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ}

/-- A single affine bound at all distances. The whole output graph
is fixed before the choices of scale and endpoints. -/
def Affine (G S : Graph V) (b a c : ℕ) :=
  ∀ x y d, Walk G.adj x y d → ∃ e, Near S x y (d+e) ∧ b*e ≤ a*d + c

theorem concat {p a b c : ℕ} (hp : 0 < p)
    (full : ∀ x y, Walk G.adj x y p → ∃ e, Near S x y (p+e) ∧ b*e ≤ a*p)
    (tail : ∀ x y n, Walk G.adj x y n → n ≤ p →
      ∃ e, Near S x y (n+e) ∧ b*e ≤ a*n+c) :
    Affine G S b a c := by
  intro x y d w
  induction d using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : n ≤ p
    · exact tail _ _ n w h
    obtain ⟨z,g,k⟩ := divide w p (by omega)
    obtain ⟨u,r,l⟩ := full _ _ g
    obtain ⟨v,s,t⟩ := ih (n-p) (by omega) z k
    refine ⟨u+v,(r.trans s).weaken (by omega),?_⟩
    have := congrArg (a*·) (show p+(n-p)=n by omega)
    rw [Nat.mul_add] at this ⊢
    omega

variable (T : Layers G S K R γ (2*γ))

theorem Layers.coarse (T : Layers G S K R γ (2*γ)) (hg : 0 < γ)
    (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) :
    Affine G S (ℓ^K) (comp ℓ γ K) (comp ℓ γ K * ℓ^K) := by
  apply concat (show 0 < ℓ^K by positivity)
  · exact fun _ _ w => ⟨_,T.stretch hl hr hg w le_rfl,(mul_comm _ _).le⟩
  · intro x y n w h
    exact ⟨_,T.stretch hl hr hg w h, by rw [mul_comm]; exact Nat.le_add_left _ _⟩

theorem Layers.ratio (T : Layers G S K R γ (2*γ)) (hg : 0 < γ)
    (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (w : Walk G.adj x y d) (hd : ℓ^K ≤ d) :
    ∃ e, Near S x y (d+e) ∧ ℓ^K*e ≤ 2*comp ℓ γ K*d := by
  obtain ⟨e,p,g⟩ := T.coarse hg hl hr x y _ w
  exact ⟨e,p,by linarith [Nat.mul_le_mul_left (comp ℓ γ K) hd]⟩

theorem Layers.residual {a : ℕ} (T : Layers G S (K+1) R γ (2*γ)) (hg : 0 < γ)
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
  have p : Near S x y (d+(q*C+max C (4*I))) := by
    rcases intervals (T.locality hsmall hr hg K (by omega)) (q+1) w hq' with p|p
    · apply p.weaken
      rw [Nat.succ_mul]; unfold C comp;omega
    have hcut := (cutoff hsmall hg (2*γ) K).trans (Nat.pow_le_pow_left
      (show ℓ+2*γ+2*γ ≤ R+2*γ+2*γ by omega) (K+1))
    rcases resolve T.sub (T.forest (K+2) (by omega) le_rfl)
        (T.bridge (K+1) (by omega) le_rfl) p (by omega) with s|⟨⟨a,g,_⟩,_⟩
    · apply s.weaken
      simp only [Nat.add_sub_cancel,extra,show K+1 ≠ 1 by omega,↓reduceIte,add_zero]
      unfold C I comp incl;omega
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

theorem Layers.globalBound (T : Layers G S (K+1) R γ (2*γ)) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K) :
    Affine G S (ℓ*(ℓ-3)) ((4*(K+1)+2)*(ℓ+2)*γ) (4*(ℓ+2)*γ*ℓ^(K+1)) := by
  apply concat (show 0 < ℓ^(K+1) by positivity)
  · intro x y w
    exact ⟨_,T.stretch (by omega : 2 ≤ ℓ) hr hg w le_rfl,(comp_bound hg hl (K+1)).2⟩
  · intro x y d w h
    obtain ⟨e,p,g⟩ := T.residual hg hl hr hk (comp_bound hg hl K).2 w h
    exact ⟨e,p, by linarith only [g,Nat.zero_le ((ℓ+2)*γ*d)]⟩
theorem Layers.plateau (T : Layers G S (K+1) R γ (2*γ)) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K) :
    Affine G S (ℓ*(ℓ-3)) (4*ℓ*(ℓ+2)*γ) (4*(ℓ+2)*γ*ℓ^(K+1)) := by
  have slope (i : ℕ) : ℓ*(ℓ-3)*comp ℓ γ i ≤ 4*ℓ*(ℓ+2)*γ*ℓ^i := by
    linarith only [Nat.mul_le_mul_left ℓ (comp_bound hg hl i).1]
  apply concat (show 0 < ℓ^(K+1) by positivity)
  · intro x y w
    exact ⟨_,T.stretch (by omega : 2 ≤ ℓ) hr hg w le_rfl,slope _⟩
  · exact fun _ _ _ => T.residual hg hl hr hk (slope K)

end Hierarchy.Upper
