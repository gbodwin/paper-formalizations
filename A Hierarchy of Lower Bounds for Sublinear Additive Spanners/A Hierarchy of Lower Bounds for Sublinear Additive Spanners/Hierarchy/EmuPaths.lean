import Hierarchy.Emulator
set_option autoImplicit false
namespace Hierarchy.Upper.Emulator
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {x y : V} {D : Edges V} {n ℓ K γ C I : ℕ}

def Local (G : Graph V) (D : Edges V) (A : Set V) (p C I : ℕ) :=
  ∀ x y n, Walk G.adj x y n → n ≤ p → Route G D x y (n+C) ∨
    (Hit G D A I x ∧ Hit G D A I y)

def Broken (G : Graph V) (D : Edges V) (A : Set V) (n C I ℓ : ℕ) (x y : V) :=
  ∃ s t a b m i j, a+m+b=n ∧ i+j < ℓ ∧
    Near G x s a ∧ Near G s t m ∧ Near G t y b ∧
    Route G D x s (a+i*C) ∧ Route G D t y (b+j*C) ∧ Hit G D A I s ∧ Hit G D A I t

theorem intervals {p C I : ℕ} {A : Set V} (locality : Local G D A p C I) (ℓ : ℕ)
    (w : Walk G.adj x y n) (hn : n ≤ ℓ*p) :
    Route G D x y (n+ℓ*C) ∨ Broken G D A n C I ℓ x y := by
  induction ℓ generalizing x n with
  | zero =>
    have h0 : n = 0 := by simpa using hn
    have eq : ∀ a b i, Walk G.adj a b i → i = 0 → a = b := by
      intro a b i e hi
      induction e with
      | nil => rfl
      | step => omega
      | join _ _ ih jh => exact (ih (by omega)).trans (jh (by omega))
    rw [eq _ _ _ w h0]
    exact Or.inl ((Route.refl _ _ _).weaken (by omega))
  | succ ℓ ih =>
    rw [Nat.succ_mul] at hn ⊢
    let a := min p n
    obtain ⟨z,l,r⟩ := divide w a (by unfold a; omega)
    have ha : a ≤ n := min_le_right _ _
    have lt : Near G x z a := ⟨_,l,le_rfl⟩
    have rt : Near G z y (n-a) := ⟨_,r,le_rfl⟩
    rcases locality x z a l (min_le_left _ _) with h|⟨hx,hz⟩ <;>
      rcases ih r (by unfold a; omega) with g|⟨s,t,b,c,m,i,j,e,k,u,v,d,us,ds,hs,ht⟩
    · exact Or.inl ((h.trans g).weaken (by omega))
    · refine Or.inr ⟨s,t,a+b,c,m,i+1,j,by omega,by omega,lt.trans u,v,d,?_,ds,hs,ht⟩
      exact (h.trans us).weaken (by rw [Nat.succ_mul]; omega)
    · exact Or.inr ⟨x,z,0,n-a,a,0,ℓ,by omega,by omega,.refl _ _,lt,rt,
        (Route.refl _ _ _).weaken (by omega),g,hx,hz⟩
    · exact Or.inr ⟨x,t,0,c,a+b+m,0,j,by omega,by omega,.refl _ _,(lt.trans u).trans v,d,
        (Route.refl _ _ _).weaken (by omega),ds,hx,ht⟩

variable [Fintype V]

theorem Plan.resolve (T : Plan G D K γ) {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ K)
    (w : Broken G D (T.A i) n C I ℓ x y) :
    Route G D x y (n+((ℓ-1)*C+4*I)) ∨
      (Hit G D (T.A (i+1)) (n+3*I) x ∧ Hit G D (T.A (i+1)) (n+3*I) y) := by
  obtain ⟨s,t,j,k,m,p,q,h,lt,g,u,v,sg,sv,⟨a,ha,l⟩,⟨z,hz,r⟩⟩ := w
  have gl := l.lift
  have gr := r.lift
  have gz : Near G a z (m+2*I) :=
    ((gl.flip.trans u).trans gr).weaken (by omega)
  by_cases e : arc D a z
  · have mid := direct e gz
    have hpc := Nat.mul_le_mul_right C (show p+q ≤ ℓ-1 by omega)
    rw [Nat.add_mul] at hpc
    exact Or.inl ((((sg.trans l).trans mid).trans (r.flip.trans sv)).weaken (by omega))
  have aux (a z : V) (ha : a ∈ T.A i) (hz : z ∈ T.A i) (g : Near G a z (m+2*I))
      (ne : (a,z) ∉ D) : Access G (T.A (i+1)) (m+2*I) a := by
    by_contra no
    exact ne (T.link i hi hn (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ha,hz,_,g,no⟩))
  obtain ⟨a',ha',l'⟩ := aux _ _ ha hz gz (fun a => e (.inl a))
  obtain ⟨z',hz',r'⟩ := aux _ _ hz ha gz.flip (fun a => e (.inr a))
  have f := T.pivot (i+1) (by omega) (by omega)
  exact Or.inr ⟨(f _ _ _ ha' ((g.trans gl).trans l')).more (by omega),
    (f _ _ _ hz' ((v.flip.trans gr).trans r')).more (by omega)⟩

theorem Plan.locality (T : Plan G D K γ) (ℓ i : ℕ) (hi : i ≤ K) :
    Local G D (T.A (i+1)) (ℓ^i) (comp ℓ γ i) (incl ℓ γ i) := by
  induction i with
  | zero => simpa [Local,comp,incl,complete,incomplete] using T.base
  | succ i ih =>
    intro x y n w hn
    unfold comp incl
    rw [complete,incomplete]
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) ℓ w hn with h|h
    · unfold comp at h
      exact Or.inl (h.weaken (by omega))
    · rw [← pow_succ'] at hn
      rcases T.resolve (by omega) hi h with p|⟨a,b⟩
      · unfold comp incl at p
        exact Or.inl (p.weaken (by omega))
      · unfold incl at a b
        exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

theorem Plan.additive (T : Plan G D 1 γ) (w : Walk G.adj x y n) :
    Route G D x y (n+4*γ) := by
  have local0 : Local G D (T.A 1) 1 0 γ := by simpa [Local] using T.base
  rcases intervals local0 n w (by simp) with h|h
  · exact h.weaken (by simp)
  rcases T.resolve le_rfl le_rfl h with p|⟨⟨a,g,_⟩,_⟩
  · simpa using p
  · rw [T.top] at g;contradiction
end
end Hierarchy.Upper.Emulator
