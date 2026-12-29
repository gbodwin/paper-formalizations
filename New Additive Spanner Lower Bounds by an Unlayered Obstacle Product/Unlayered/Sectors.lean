import Unlayered.Rigidity
import Unlayered.Accounting

namespace Unlayered.Outer
open Finset Base Accounting

/-- Antipodes cannot both occur under the signed convention of Definition 4. -/
theorem no_antipodes {W : Set (ℤ × ℤ)} (hw : Strong W)
    {v : ℤ × ℤ} (hv : v ∈ W) (hn : -v ∈ W) : -v = v := by
  have he := hw v hv 1 (fun _ => -v) (fun _ => -1)
    (fun _ => hn) (by simp) (by simp) (by simp)
  simpa using he 0 (by simp)

/-- A concrete obstruction even with both coefficients nonzero and no zero vector. -/
theorem signed_example : ¬Strong {(1,0),(-1,0)} := by
  intro h
  have he := no_antipodes h (v := (1,0)) (by simp) (by simp)
  norm_num at he

/-- Arbitrarily small sectors through a fixed point cannot obey a bound
proportional to width at fixed radius, even with arbitrary finite constant A. -/
theorem tiny_sector {ι : Type*} (S : Finset ι) (θ : ι → ℝ) {a : ι} (ha : a ∈ S)
    (A : ℝ) (hA : 0 < A) :
    ∃ ψ : ℝ, 0 < ψ ∧ A*ψ <
      ((S.filter fun i => θ a ≤ θ i ∧ θ i ≤ θ a + ψ).card : ℝ) := by
  let ψ := 1/(2*A)
  have hψ : 0 < ψ := by unfold ψ; positivity
  refine ⟨ψ,hψ,?_⟩
  have hmem : a ∈ S.filter (fun i => θ a ≤ θ i ∧ θ i ≤ θ a + ψ) :=
    mem_filter.mpr ⟨ha, le_rfl, by linarith⟩
  have hc := card_pos.mpr ⟨a,hmem⟩
  have hc' : (1 : ℝ) ≤ ((S.filter fun i => θ a ≤ θ i ∧ θ i ≤ θ a + ψ).card : ℝ) := by
    exact_mod_cast hc
  apply lt_of_lt_of_le _ hc'
  unfold ψ
  field_simp
  linarith

/-- Corrected sector estimate by angular spacing. The additive constant
can be absorbed on the scale used to skip between stripes. -/
theorem sector {ι : Type*} (S : Finset ι) (θ : ι → ℝ) {δ : ℝ}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |θ i - θ j|)
    {a b : ℝ} (hab : a ≤ b)
    (hinside : ∀ i ∈ S, a ≤ θ i ∧ θ i ≤ b) :
    ((S.card : ℝ) - 1)*δ ≤ b-a ∨ S = ∅ := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact Or.inr h
    left
    obtain ⟨x,hx,hmin⟩ := exists_min_image S θ h
    have hs : S.erase x ⊂ S := erase_ssubset hx
    have hi : ∀ i ∈ S.erase x, a+δ ≤ θ i ∧ θ i ≤ b := by
      intro i hi
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      have hdist := hsep i hm x hx hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ hm))] at hdist
      exact ⟨by linarith [(hinside x hx).1],(hinside i hm).2⟩
    have hc : (S.card : ℝ) = ((S.erase x).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hx).symm
    rw [hc]
    rcases (S.erase x).eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he,card_empty,Nat.cast_zero]; linarith
    have step := ih (S.erase x) hs (fun i hi' j hj =>
      hsep i (hs.1 hi') j (hs.1 hj)) ((hi y hy).1.trans (hi y hy).2) hi
    rcases step with h'|h'
    · linarith
    · simp [h'] at hy

def sq (u : ℤ × ℤ) := u.1^2 + u.2^2
def dot (v u : ℤ × ℤ) := v.1*u.1 + v.2*u.2

/-- A squared chord longer than the squared-radius spread suffices to
preserve Lemma 7(3) in both directions. -/
theorem chord {u v : ℤ × ℤ} {D : ℤ}
    (h : sq u - sq v ≤ D) (hd : D < sq (u-v)) :
    dot v u < sq v := by
  simp only [sq,Prod.fst_sub,Prod.snd_sub,dot] at *
  linarith

theorem exposed {W : Set (ℤ × ℤ)} {D : ℤ}
    (ho : ∀ v ∈ W, 0 < v.1 ∧ 0 ≤ v.2)
    (hr : ∀ u ∈ W, ∀ v ∈ W, sq u - sq v ≤ D)
    (hs : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → D < sq (u-v))
    {v : ℤ × ℤ} (hv : v ∈ W) : Exposes W v v.1 v.2 := by
  have ha := ho v hv
  have hp : 0 < v.1*v.1 + v.2*v.2 :=
    add_pos_of_pos_of_nonneg (mul_pos ha.1 ha.1) (mul_nonneg ha.2 ha.2)
  refine ⟨hp,?_⟩
  intro u hu
  have hb := ho u hu
  have h₀ := add_pos_of_pos_of_nonneg (mul_pos ha.1 hb.1) (mul_nonneg ha.2 hb.2)
  refine ⟨by linarith,?_⟩
  by_cases h : u = v
  · subst u; simp
  have hh := chord (hr u hu v hv) (hs u hu v hv h)
  simp only [dot,sq,pow_two] at hh
  exact ⟨hh.le,fun he => (hh.ne he).elim⟩

theorem convex {W : Set (ℤ × ℤ)} {D : ℤ}
    (ho : ∀ v ∈ W, 0 < v.1 ∧ 0 ≤ v.2)
    (hr : ∀ u ∈ W, ∀ v ∈ W, sq u - sq v ≤ D)
    (hs : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → D < sq (u-v)) :
    Strong W := strong_of_exposed (fun _ hv => ⟨_,_,exposed ho hr hs hv⟩)

end Unlayered.Outer
