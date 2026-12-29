import VFTEmulators.FanLocal
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def mass (τ b : ℕ) := ∑ e ∈ Chrono.psi (view J R) τ 2 (last m p),
  (Chrono.localWords (hist J R) b 2 e).card
def AY (p : ℕ) (ij : Fin m × Fin m) : N m p × N m p := (a ij.1,y ij.2)
theorem massBound (ok : Good J R) (τ b : ℕ) (big : 3*m+6 < b) :
    (rows R).card * (keep J R).card ≤ mass J R τ b := by
  have hx : ∀ b ∈ rows R, ∃ i, b = x i ∧ untouched R (x i) := by
    intro b g
    obtain ⟨l,h⟩ := mem_sdiff.mp g
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact ⟨i,rfl,leftClean R h⟩
  have inH {i j : N m p} (g : s(i,j) ∈ span J R) (t : tag J i j < 8) :
      Adj (hist J R).toFinset i j := by
    rw [before]
    exact ⟨simple J _ _ (((rule J R _).mp g).1),(prior_mem J R).mpr ⟨g,sooner J t⟩⟩
  have inj : Function.Injective (AY (m := m) p) := by rintro ⟨_,_⟩ ⟨_,_⟩;simp [AY]
  rw [← card_image_of_injective (keep J R) inj]
  apply mass_lower (hist J R) b w
  · intro d h q g
    obtain ⟨i,rfl,hi⟩ := hx d h
    obtain ⟨ij,f,rfl⟩ := mem_image.mp g
    exact fresh J R ok τ i ij.2 hi (leftClean R (mem_filter.mp f).2.1)
  · intro d h
    obtain ⟨i,rfl,_⟩ := hx d h
    exact inH ((seed J R).2 i).1 (by change 2 < 8;decide)
  · intro q g
    obtain ⟨ij,f,rfl⟩ := mem_image.mp g
    obtain ⟨d,_,a⟩ := mem_filter.mp f
    constructor
    · apply inH
      · change s(w,N.a ij.1) ∈ _
        rw [Sym2.eq_swap];exact ((seed J R).2 ij.1).2.1
      change 2 < 8;decide
    exact inH a (by simp [AY,tag,d])
  exact fun _ _ _ _ => localHist J R big _
theorem large (ok : Good J R) (far : Far J p) {h : ℕ} (hp : 1 ≤ h) (cap : Cap J h)
    (dense : m*h ≤ 2*J.card) (τ b : ℕ) (big : 3*m+6 < b) :
    m*m*h ≤ 16*mass J R τ b := by
  have small := ok.small
  have rsize : m ≤ 2*(rows R).card := by
    have d := smudge R
    have eq := card_sdiff_add_card (univ.image (x (p := p) (m := m))) (dirty R)
    have e := card_le_card (subset_union_left (s₁ := univ.image (x (p := p) (m := m))) (s₂ := dirty R))
    rw [← eq,card_image_of_injective _ (show Function.Injective (x (p := p) (m := m)) from fun _ _ => N.x.inj),
      card_univ,Fintype.card_fin] at e
    unfold rows;omega
  have ksize : m*h ≤ 8*(keep J R).card := by
    have g := lost J R far cap
    have e := Nat.mul_le_mul_right h small
    have d := Nat.mul_le_mul_left R.card hp
    nlinarith only [g,e,d,dense,Nat.zero_le (R.card*h)]
  rw [mul_assoc]
  exact (Nat.mul_le_mul rsize ksize).trans (by
    rw [show 2*(rows R).card*(8*(keep J R).card) = 16*((rows R).card*(keep J R).card) by ring]
    exact Nat.mul_le_mul_left _ (massBound J R ok τ b big))

end
end VFTEmulators.Gadget
