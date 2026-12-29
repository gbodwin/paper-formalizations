import Better.Overlay
import Mathlib.FieldTheory.Finite.GaloisField

namespace Better.Layers

variable {l : ℕ} {F : Type} [Field F]

/-- Interpolate with the affine line through two points. Only the injectivity
of the layer coordinates matters, so prime powers work as well as primes. -/
def affine (c : Fin (l+1) ↪ F) (x y : Point l F) (i : Fin (l+1)) :=
  (y.2-x.2)/(c y.1-c x.1)*(c i-c x.1)+x.2

def affineLines (c : Fin (l+1) ↪ F) : Lines l F where
  line := affine c
  left := by intros; simp [affine]
  right := by
    intro x y ne
    have nz : c y.1-c x.1 ≠ 0 := sub_ne_zero.mpr (c.injective.ne ne.symm)
    simp [affine,div_mul_cancel₀ _ nz]
  unique := by
    intro x y a b _ ne ha hb
    have nz : c b.1-c a.1 ≠ 0 := sub_ne_zero.mpr (c.injective.ne ne.symm)
    let m := (y.2-x.2)/(c y.1-c x.1)
    change m*(c a.1-c x.1)+x.2 = a.2 at ha
    change m*(c b.1-c x.1)+x.2 = b.2 at hb
    have eq : (b.2-a.2)/(c b.1-c a.1) = m := by
      apply (div_eq_iff nz).mpr
      rw [← ha,← hb]
      ring
    funext i
    change (b.2-a.2)/(c b.1-c a.1)*(c i-c a.1)+a.2 = m*(c i-c x.1)+x.2
    rw [eq,← ha]
    ring

def thin (l : ℕ) : Lines l Unit where
  line _ _ _ := ()
  left _ _ _ := rfl
  right _ _ _ := rfl
  unique _ _ _ _ _ _ _ _ := rfl

theorem field_width {t l : ℕ} (ht : 0 < t) (hl : l+1 ≤ 2^t) :
    ∃ (W : Type) (_ : Fintype W), Fintype.card W = 2^t ∧ Nonempty W ∧ Nonempty (Lines l W) := by
  let W := GaloisField 2 t
  let : Fintype W := Fintype.ofFinite _
  have q : Fintype.card W = 2^t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 t ht.ne'
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (l+1)) (β := W) (by rw [Fintype.card_fin,q]; exact hl)
  exact ⟨W,inferInstance,q,⟨0⟩,⟨affineLines c⟩⟩

end Better.Layers
