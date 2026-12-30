import Stage13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ}

structure System (G S : Graph V) (K R γ : ℕ) where
  centers : ℕ → Set V
  sub : ∀ x y, S.adj x y → G.adj x y
  stage : Stage G S (centers 2) γ
  forest : ∀ i, 1 ≤ i → i ≤ K+1 → Forest G S (centers i)
  bridge : ∀ i, 2 ≤ i → i ≤ K → Join G S (centers i) (centers (i+1))
    ((R+2*γ)^i) 0 0
  top : centers (K+1) = ∅

theorem System.locality (T : System G S K R γ) (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ K) :
    Local G S (T.centers (i+1)) (ℓ^i) (complete ℓ γ 0 i) (incomplete ℓ γ 0 i) := by
  induction i,lo using Nat.le_induction with
  | base =>
    intro x y n w hn
    simp only [complete,incomplete,pow_one,extra,margin,↓reduceIte,mul_zero,
      zero_add,add_zero,Nat.zero_max] at hn ⊢
    rcases T.stage x y n w with a|⟨⟨u,hu,p⟩,⟨v,hv,q⟩⟩
    · exact Or.inl (a.weaken (by omega))
    have f := T.forest 2 (by omega) (by omega)
    exact Or.inr ⟨(f _ _ _ hu p).more (by omega),(f _ _ _ hv q).more (by omega)⟩
  | succ i lo ih =>
    intro x y n w hn
    have hcut := (cutoff hl hg 0 i).trans (Nat.pow_le_pow_left
      (show ℓ+2*γ+0 ≤ R+2*γ by omega) (i+1))
    rw [complete,incomplete]
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) ℓ w hn with h|h
    · exact Or.inl (h.weaken (by omega))
    · rw [← pow_succ'] at hn
      rcases resolve T.sub (T.forest _ (by omega) (by omega)) (T.bridge _ (by omega) hi) h
        (by omega) with p|⟨a,b⟩
      · exact Or.inl (p.weaken (by omega))
      · exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

theorem dominate (ℓ γ i : ℕ) : complete ℓ γ 0 i ≤ comp ℓ γ i ∧
    incomplete ℓ γ 0 i ≤ incl ℓ γ i := by
  unfold comp incl
  induction i with
  | zero => simp [complete,incomplete]
  | succ i ih =>
    simp only [complete,incomplete,margin]
    constructor
    · gcongr
      all_goals first | exact ih.1 | exact ih.2
    · split <;> omega

theorem System.stretch (T : System G S K R γ) (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (hk : 1 ≤ K) (w : Walk G.adj x y d) (hd : d ≤ ℓ^K) :
    Near S x y (d+comp ℓ γ K) := by
  rcases T.locality hl hr hg K hk le_rfl x y d w hd with h|⟨⟨a,g,_⟩,_⟩
  · exact h.weaken (Nat.add_le_add_left (dominate _ _ _).1 _)
  · rw [T.top] at g; contradiction
end Walk13
end
