import Hierarchy.Intervals
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V}
variable {ℓ γ κ C I L e b n : ℕ} {A B : Set V}

/-- Inclusion of a nearest-center forest in the output. -/
def Forest (G S : Graph V) (B : Set V) :=
  ∀ x v n, v ∈ B → Near G x v n → Access S B n x

/-- Either center-to-center travel is provided, or both centers are
close to the next sample. b allows slack in the open-ball test. -/
def Join (G S : Graph V) (A B : Set V) (L e b : ℕ) :=
  ∀ u ∈ A, ∀ v ∈ A, ∀ m ≤ L, Near G u v m →
    Near S u v (m+e) ∨ (Access G B (m+b) u ∧ Access G B (m+b) v)

theorem Access.more (h : Access S B n x) {m : ℕ} (l : n ≤ m) : Access S B m x := by
  obtain ⟨u,g,p⟩ := h
  exact ⟨_,g,p.weaken l⟩

theorem resolve (hs : ∀ x y, S.adj x y → G.adj x y)
    (forest : Forest G S B) (join : Join G S A B L e b)
    (w : Broken G S A n C I ℓ x y) (bound : n + 2*I ≤ L) :
    Near S x y (n+((ℓ-1)*C+4*I+e)) ∨
      (Access S B (n+3*I+b) x ∧ Access S B (n+3*I+b) y) := by
  obtain ⟨s,t,i,j,m,p,q,h,k,g,u,v,sg,sv,⟨a,ha,l⟩,⟨z,hz,r⟩⟩ := w
  have gl := l.lift hs
  have gr := r.lift hs
  have gz : Near G a z (m+2*I) :=
    ((gl.flip.trans u).trans gr).weaken (by omega)
  rcases join a ha z hz _ (show m+2*I ≤ L by omega) gz with mid|⟨⟨a',ha',l'⟩,⟨z',hz',r'⟩⟩
  · have hpc := Nat.mul_le_mul_right C (show p+q ≤ ℓ-1 by omega)
    rw [Nat.add_mul] at hpc
    exact Or.inl ((((sg.trans l).trans mid).trans (r.flip.trans sv)).weaken (by omega))
  · exact Or.inr ⟨(forest _ _ _ ha' ((g.trans gl).trans l')).more (by omega),
      (forest _ _ _ hz' ((v.flip.trans gr).trans r')).more (by omega)⟩

def extra (γ i : ℕ) := if i = 1 then 2*γ else 0
def margin (κ i : ℕ) := if i = 1 then κ else 0

def incomplete (ℓ γ κ : ℕ) : ℕ → ℕ
  | 0 => γ
  | i+1 => ℓ^(i+1) + 3*incomplete ℓ γ κ i + margin κ (i+1)

/-- The case analysis in the proof of 3.4 needs the maximum. -/
def complete (ℓ γ κ : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (ℓ*complete ℓ γ κ i)
    ((ℓ-1)*complete ℓ γ κ i + 4*incomplete ℓ γ κ i + extra γ (i+1))

theorem cutoff (hl : 2 ≤ ℓ) (hg : 0 < γ) (κ i : ℕ) :
    ℓ^(i+1) + 2*incomplete ℓ γ κ i ≤ (ℓ+2*γ+κ)^(i+1) := by
  induction i with
  | zero => simp [incomplete]
  | succ i ih =>
    have h := Nat.mul_le_mul_left (ℓ+2*γ+κ) ih
    rw [incomplete,pow_succ' ℓ (i+1),pow_succ' (ℓ+2*γ+κ) (i+1)]
    have hm : margin κ (i+1) ≤ κ := by unfold margin; split <;> omega
    have he : 2 ≤ ℓ^(i+1) := hl.trans (Nat.le_self_pow (by omega) ℓ)
    have h1 := Nat.mul_le_mul_right (ℓ^(i+1)) (show 2 ≤ 2*γ by omega)
    have h2 := Nat.mul_le_mul_left κ he
    have h3 := Nat.mul_le_mul_right (incomplete ℓ γ κ i) (show 3 ≤ ℓ+2*γ+κ by omega)
    linarith

structure Layers (G S : Graph V) (K R γ κ : ℕ) where
  centers : ℕ → Set V
  sub : ∀ x y, S.adj x y → G.adj x y
  base : Local G S (centers 1) 1 0 γ
  forest : ∀ i, 1 ≤ i → i ≤ K+1 → Forest G S (centers i)
  bridge : ∀ i, 1 ≤ i → i ≤ K → Join G S (centers i) (centers (i+1))
    ((R+2*γ+κ)^i) (extra γ i) (margin κ i)
  top : centers (K+1) = ∅

variable {K R : ℕ}

theorem Layers.locality (T : Layers G S K R γ κ) (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (i : ℕ) (hi : i ≤ K) :
    Local G S (T.centers (i+1)) (ℓ^i) (complete ℓ γ κ i) (incomplete ℓ γ κ i) := by
  induction i with
  | zero => simpa [complete,incomplete] using T.base
  | succ i ih =>
    intro x y n w hn
    have hcut := (cutoff hl hg κ i).trans (Nat.pow_le_pow_left
      (show ℓ+2*γ+κ ≤ R+2*γ+κ by omega) (i+1))
    rw [complete,incomplete]
    rw [pow_succ'] at hn
    rcases intervals (ih (by omega)) ℓ w hn with h|h
    · exact Or.inl (h.weaken (by omega))
    · rw [← pow_succ'] at hn
      rcases resolve T.sub (T.forest _ (by omega) (by omega)) (T.bridge _ (by omega) hi) h
        (by omega) with p|⟨a,b⟩
      · exact Or.inl (p.weaken (by omega))
      · exact Or.inr ⟨a.more (by omega),b.more (by omega)⟩

theorem Layers.stretch (T : Layers G S K R γ κ) (hl : 2 ≤ ℓ) (hr : ℓ ≤ R) (hg : 0 < γ)
    (w : Walk G.adj x y n) (hn : n ≤ ℓ^K) :
    Near S x y (n+complete ℓ γ κ K) := by
  rcases T.locality hl hr hg K le_rfl x y n w hn with h|⟨⟨a,g,_⟩,_⟩
  · exact h
  · rw [T.top] at g; contradiction
end Hierarchy.Upper
