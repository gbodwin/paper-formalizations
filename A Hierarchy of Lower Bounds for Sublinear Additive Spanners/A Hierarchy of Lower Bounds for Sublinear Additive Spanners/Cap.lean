import Both
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {ℓ γ κ d K R : ℕ}

/-- The range needed by the repaired local induction grows with R^i even at R = 4. -/
theorem capBound (hr : ℓ ≤ R) (h4 : 4 ≤ R) (hg : 0 < γ) (he : κ = 2*γ) (i : ℕ) :
    ℓ^(i+1) + 2*incomplete ℓ γ κ i ≤ 4*γ*R^(i+1) := by
  have a (j : ℕ) : ℓ^j ≤ γ*R^j := (Nat.pow_le_pow_left hr j).trans (Nat.le_mul_of_pos_left _ hg)
  have b (j : ℕ) : 4*(γ*R^j) ≤ γ*R^(j+1) := by
    rw [pow_succ,mul_comm 4,← mul_assoc γ]
    exact Nat.mul_le_mul_left _ h4
  have c : incomplete ℓ γ κ i ≤ 6*(γ*R^i) := by
    induction i with
    | zero => simp [incomplete];omega
    | succ i ih =>
      have h : γ ≤ γ*R^i := Nat.le_mul_of_pos_right _ (by positivity)
      have m : margin κ (i+1) ≤ 2*γ := by unfold margin;split <;> omega
      rw [incomplete]
      have := a (i+1)
      have := b i
      omega
  rw [mul_assoc]
  have := a (i+1)
  have := b i
  omega

structure Cap (G S : Graph V) (K R γ κ : ℕ) where
  centers : ℕ → Set V
  sub : ∀ x y, S.adj x y → G.adj x y
  base : Local G S (centers 1) 1 0 γ
  forest : ∀ i, 1 ≤ i → i ≤ K+1 → Forest G S (centers i)
  bridge : ∀ i, 1 ≤ i → i ≤ K → Join G S (centers i) (centers (i+1))
    (4*γ*R^i) (extra γ i) (margin κ i)
  lower : 4 ≤ R
  slack : κ = 2*γ
  top : centers (K+1) = ∅

variable {n : ℕ}

theorem Cap.locality (T : Cap G S K R γ κ) (_hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (i : ℕ) (hi : i ≤ K) :
    Local G S (T.centers (i+1)) (ℓ^i) (complete ℓ γ κ i) (incomplete ℓ γ κ i) := by
  induction i with
  | zero => simpa [complete,incomplete] using T.base
  | succ i ih =>
    intro x y n w hn
    have hcut := capBound hr T.lower hg T.slack i
    rw [complete,incomplete]
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) ℓ w hn with h|h
    · exact Or.inl (h.weaken (by omega))
    · rw [← pow_succ'] at hn
      rcases resolve T.sub (T.forest _ (by omega) (by omega)) (T.bridge _ (by omega) hi) h
        (by omega) with p|⟨a,b⟩
      · exact Or.inl (p.weaken (by omega))
      · exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

theorem Cap.stretch (T : Cap G S K R γ κ) (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (w : Walk G.adj x y n) (hn : n ≤ ℓ^K) :
    Near S x y (n+complete ℓ γ κ K) := by
  rcases T.locality hl hr hg K le_rfl x y n w hn with h|⟨⟨a,g,_⟩,_⟩
  · exact h
  · rw [T.top] at g; contradiction
variable (T : Cap G S K R γ (2*γ))

theorem Cap.coarse (T : Cap G S K R γ (2*γ)) (hg : 0 < γ)
    (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) :
    Affine G S (ℓ^K) (comp ℓ γ K) (comp ℓ γ K * ℓ^K) := by
  apply concat (show 0 < ℓ^K by positivity)
  · exact fun _ _ w => ⟨_,T.stretch hl hr hg w le_rfl,(mul_comm _ _).le⟩
  · intro x y n w h
    exact ⟨_,T.stretch hl hr hg w h, by rw [mul_comm]; exact Nat.le_add_left _ _⟩

theorem Cap.ratio (T : Cap G S K R γ (2*γ)) (hg : 0 < γ)
    (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (w : Walk G.adj x y d) (hd : ℓ^K ≤ d) :
    ∃ e, Near S x y (d+e) ∧ ℓ^K*e ≤ 2*comp ℓ γ K*d := by
  obtain ⟨e,p,g⟩ := T.coarse hg hl hr x y _ w
  exact ⟨e,p,by linarith [Nat.mul_le_mul_left (comp ℓ γ K) hd]⟩

theorem Cap.residual {a : ℕ} (T : Cap G S (K+1) R γ (2*γ)) (hg : 0 < γ)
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
    have hcut := capBound hr T.lower hg (rfl : 2*γ = 2*γ) K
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

theorem Cap.globalBound (T : Cap G S (K+1) R γ (2*γ)) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K) :
    Affine G S (ℓ*(ℓ-3)) ((4*(K+1)+2)*(ℓ+2)*γ) (4*(ℓ+2)*γ*ℓ^(K+1)) := by
  apply concat (show 0 < ℓ^(K+1) by positivity)
  · intro x y w
    exact ⟨_,T.stretch (by omega : 2 ≤ ℓ) hr hg w le_rfl,(comp_bound hg hl (K+1)).2⟩
  · intro x y d w h
    obtain ⟨e,p,g⟩ := T.residual hg hl hr hk (comp_bound hg hl K).2 w h
    exact ⟨e,p, by linarith only [g,Nat.zero_le ((ℓ+2)*γ*d)]⟩
theorem Cap.plateau (T : Cap G S (K+1) R γ (2*γ)) (hg : 0 < γ)
    (hl : 4 ≤ ℓ) (hr : ℓ ≤ R) (hk : 1 ≤ K) :
    Affine G S (ℓ*(ℓ-3)) (4*ℓ*(ℓ+2)*γ) (4*(ℓ+2)*γ*ℓ^(K+1)) := by
  have slope (i : ℕ) : ℓ*(ℓ-3)*comp ℓ γ i ≤ 4*ℓ*(ℓ+2)*γ*ℓ^i := by
    linarith only [Nat.mul_le_mul_left ℓ (comp_bound hg hl i).1]
  apply concat (show 0 < ℓ^(K+1) by positivity)
  · intro x y w
    exact ⟨_,T.stretch (by omega : 2 ≤ ℓ) hr hg w le_rfl,slope _⟩
  · exact fun _ _ _ => T.residual hg hl hr hk (slope K)

end Hierarchy.Upper
