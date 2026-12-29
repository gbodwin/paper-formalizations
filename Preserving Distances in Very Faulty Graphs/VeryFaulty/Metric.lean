import VeryFaulty.Amplify
namespace VeryFaulty.Unit
open Finset Sum
variable {V I J : Type} {K : Edges V} {X : I → V} {Y : J → V} {L g : ℕ}

def Separated (K : Edges V) (X : I → V) (Y : J → V) (L : ℕ) : Prop :=
  ∀ i j d, Walk K one (X i) (Y j) d → L ≤ d

def Far (K : Edges V) (x y : V) (d : ℕ) : Prop := ∀ a, Walk K one x y a → d ≤ a

/-- A truncated multisource potential, including infinite distances.
The nominated left terminal starts at zero and all other sources at g. -/
theorem core_potential (sep : Separated K X Y L) (i : I) (j : J)
    (far : Far K (X i) (Y j) (L+g)) :
    ∃ φ, Feasible K one φ ∧ φ (X i) = 0 ∧ φ (Y j) = L+g ∧
      (∀ x, φ (X x) ≤ g) ∧ (∀ y, L ≤ φ (Y y)) ∧ ∀ x, φ x ≤ L+g := by
  classical
  let off := fun x : I => if x = i then 0 else g
  let P := fun v a => a = L+g ∨ ∃ x b, Walk K one (X x) v b ∧ off x + b = a
  have ex (v) : ∃ a, P v a := ⟨L+g,.inl rfl⟩
  let φ := fun v => Nat.find (ex v)
  have spec (v) : P v (φ v) := Nat.find_spec (ex v)
  have cap (v) : φ v ≤ L+g := Nat.find_min' (ex v) (.inl rfl)
  have left (x) : φ (X x) ≤ off x :=
    Nat.find_min' (ex _) (.inr ⟨x,0,.nil,rfl⟩)
  refine ⟨φ,?_,?_,?_,?_,?_,cap⟩
  · intro x y he
    constructor
    · rcases spec x with h|⟨u,b,p,h⟩
      · have := cap y; omega
      exact Nat.find_min' (ex _) (.inr ⟨u,_,p.forward he,by rw [← add_assoc,h]⟩)
    · rcases spec y with h|⟨u,b,p,h⟩
      · have := cap x; omega
      exact Nat.find_min' (ex _) (.inr ⟨u,_,p.backward he,by rw [← add_assoc,h]⟩)
  · simpa [off] using left i
  · apply Nat.le_antisymm (cap _)
    rcases spec (Y j) with h|⟨u,b,p,h⟩
    · omega
    by_cases hu : u = i
    · subst u; have := far b p; omega
    · have := sep u j b p
      simp [off,hu] at h; omega
  · intro x
    exact (left x).trans (by unfold off; split <;> omega)
  · intro y
    rcases spec (Y y) with h|⟨u,b,p,h⟩
    · omega
    have := sep u y b p
    omega

def Ready (T : Tree) (x : T.L) (F : Edges T.V) (d h g : ℕ) : Prop :=
  F ⊆ T.graph ∧ F.card ≤ h ∧ Walk (T.graph \ F) one T.root (T.leaf x) d ∧
    ∀ m : T.L → ℕ, m x = 0 → (∀ j, m j ≤ g) →
      ∃ φ, Feasible (T.graph \ F) one φ ∧ φ T.root = 0 ∧
        (∀ j, φ (T.leaf j) = d+m j) ∧ ∀ y, φ y ≤ d+g

theorem prepare {T : Tree} {h : ℕ} (a : Adapt T h g) (x : T.L) :
    ∃ F d, Ready T x F d h g := by
  obtain ⟨F,hf,hc,d,p,r⟩ := a.2.2 x
  exact ⟨F,d,hf,hc,p,r⟩

theorem labels {T : Tree} {h d : ℕ} {F : Edges T.V} (u : I ↪ T.L) (i : I)
    (r : Ready T (u i) F d h g) (m : I → ℕ) (hm : m i = 0) (hb : ∀ x, m x ≤ g) :
    ∃ φ, Feasible (T.graph \ F) one φ ∧ φ T.root = 0 ∧
      (∀ x, φ (T.leaf (u x)) = d+m x) ∧ ∀ y, φ y ≤ d+g := by
  classical
  let e := Function.extend u m (fun _ => 0)
  have he (x) : e (u x) = m x := u.injective.extend_apply _ _ x
  have bound (y) : e y ≤ g := by
    by_cases hy : ∃ x, u x = y
    · obtain ⟨x,rfl⟩ := hy
      rw [he]; exact hb x
    · unfold e; rw [Function.extend_apply' _ _ _ hy]; exact Nat.zero_le _
  obtain ⟨φ,hφ,h0,hx,hcap⟩ := r.2.2.2 e ((he i).trans hm) bound
  exact ⟨φ,hφ,h0,fun x => by rw [hx,he],hcap⟩

theorem combine {W : Type} [DecidableEq V] [DecidableEq W] {G F : Edges V}
    {D H : Edges W} {B : Finset (V × W)} {φ : V → ℕ} {ψ : W → ℕ}
    (hl : Feasible (G \ F) one φ) (hr : Feasible (H \ D) one ψ)
    (hc : ∀ ⦃x y⦄, (x,y) ∈ B → ψ y ≤ φ x+1 ∧ φ x ≤ ψ y+1) :
    Feasible (join G H B \ fail F D) one (Sum.elim φ ψ) := by
  refine joined_potential (Subset.refl _) ?_ ?_ (fun _ _ he _ => hc he)
  · exact fun _ _ he => hl (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _) he)
  · exact fun _ _ he => hr (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _) he)
end VeryFaulty.Unit
