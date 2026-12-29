import VFTEmulators.FanScale
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def forcesMass (s : ℕ) :=
  last m p ∈ span J R ∧ chosen J R (last m p) = {w,z} ∧
  (∀ e ∈ span J R, predicate J R e (chosen J R e)) ∧
  ∀ τ b : ℕ, 3*m + 6 < b → s*(s^42)^2 ≤ 16 * mass J R τ b

theorem lengthThree {s : ℕ} (hs : 65 ≤ s) (dvd : 3 ∣ s) :
    (s^42)^3 = 3 * Fintype.card (N (s^40) (pad s)) ∧
    3*s^40 + 6 < 96*s^42 ∧
    ∃ J : Net (s^40), Far J (pad s) ∧ Cap J (s^5) ∧ s^40*s^5 ≤ 2*J.card ∧
      s*(riskSet J (pad s) s).card ≤ 24684000000 * total (Coin (N (s^40) (pad s))) (s^84) ∧
      ∀ z : Sample (s^40) (pad s) s, z ∉ riskSet J (pad s) s →
        forcesMass J (winners J z) s ∧ ∀ R ⊆ winners J z, forcesMass J R s := by
  have hp : 0 < s := by omega
  obtain ⟨J,far,cap,dense⟩ := supply _ (pad s) _ (space hs)
  refine ⟨tuned hs dvd,capacity hs,J,far,cap,dense,controlSet J hp rfl cap,?_⟩
  intro tape ok
  suffices all : ∀ R ⊆ winners J tape, forcesMass J R s from ⟨all _ (Subset.refl _),all⟩
  intro R sub
  have good := clean J R rfl tape ok sub
  have finalTest := finish J R good
  refine ⟨(accept J R _ _).mpr ⟨by simp [tag],_,finalTest⟩,preferred J R finalTest rfl,
    sound J R,?_⟩
  intro τ b big
  rw [show s*(s^42)^2 = s^40*s^40*s^5 by ring]
  exact large J R good far (Nat.one_le_pow _ _ hp) cap dense τ b big

end
end VFTEmulators.Gadget
