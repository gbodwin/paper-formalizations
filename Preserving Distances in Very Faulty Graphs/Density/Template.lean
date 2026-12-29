import Density.Active
namespace VeryFaulty.Unit.Density
open Finset Matching AB Tracks
variable {A : Type} [Nonempty A] {h : ℕ}
set_option exponentiation.threshold 50000

/-- Any subrelation of the actual canonical endpoints in the audited
template, even with an arbitrary direction set on a single sphere. -/
theorem template (hh : 2^60 ≤ h) (f : A ↪ Starts h)
    (flat : ∀ a b, norm (f a) = norm (f b))
    (R : Sources h → Targets h → Prop)
    (canonical : ∀ i j, R i j → ∃ r : RouteId (Starts h) A (Copies h),
      x r = i ∧ y (layered f flat h) r = j) :
    h^1902*(mass R univ)^756 <
      (Fintype.card (Sources h)*Fintype.card (Targets h))^756 := by
  classical
  let a₀ : A := Classical.arbitrary _
  have ex (i : Sources h) (j : Targets h) : ∃ d : A × A, R i j → j.2 = move f i d (Fin.last h) := by
    by_cases r : R i j
    · obtain ⟨⟨c,s,t,a,b⟩,rfl,rfl⟩ := canonical i j r
      exact ⟨(a,b),fun _ => rfl⟩
    exact ⟨(a₀,a₀),fun h => (r h).elim⟩
  let dir := fun i j => (ex i j).choose
  let S := Function.Embedding.refl (Sources h)
  let T := Function.Embedding.refl (Targets h)
  obtain ⟨s,t,u,_⟩ := rates hh
  rw [← card_univ (α := Targets h)]
  apply fixed hh f (norm (f a₀)) (fun a => flat a a₀) S T R univ dir
    (fun i j _ => (ex i j).choose_spec)
  · apply (card_le_univ _).trans
    apply u.trans
    calc
      _ ≤ h*h^1267 := Nat.mul_le_mul_right _ (by omega)
      _ = h^1268 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  · rw [card_univ]
    unfold Sources Targets
    rw [s]
    calc
      _ = h^950*h^1267 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ t

/-- Explicit lower power test for subpolynomial loss along a sequence. -/
def NearFull (size product edges : ℕ → ℕ) :=
  ∀ k : ℕ, 0 < k → ∃ start : ℕ, ∀ i ≥ start, product i ^ k ≤ size i * edges i ^ k

theorem excludes {size product edges : ℕ → ℕ} {k : ℕ} (pos : 0 < k)
    (eventual : ∃ start : ℕ, ∀ i ≥ start, size i * edges i ^ k < product i ^ k) :
    ¬ NearFull size product edges := by
  intro full
  obtain ⟨a,ha⟩ := eventual
  obtain ⟨b,hb⟩ := full k pos
  exact (ha (max a b) (le_max_left _ _)).not_ge (hb _ (le_max_right _ _))

theorem sequenceLoss (H : ℕ → ℕ) (large : ∃ a : ℕ, ∀ i ≥ a, 2^60 ≤ H i)
    (D : ℕ → Type) [∀ i, Nonempty (D i)]
    (f : ∀ i, D i ↪ Starts (H i)) (flat : ∀ i a b, norm (f i a) = norm (f i b))
    (R : ∀ i, Sources (H i) → Targets (H i) → Prop)
    (canonical : ∀ i s t, R i s t → ∃ r : RouteId (Starts (H i)) (D i) (Copies (H i)),
      x r = s ∧ y (layered (f i) (flat i) (H i)) r = t) :
    ¬ NearFull (fun i => H i ^ 1902)
      (fun i => Fintype.card (Sources (H i))*Fintype.card (Targets (H i)))
      (fun i => mass (R i) univ) := by
  obtain ⟨a,ha⟩ := large
  exact excludes (k := 756) (by decide)
    ⟨a,fun i hi => template (ha i hi) (f i) (flat i) (R i) (canonical i)⟩
end VeryFaulty.Unit.Density
