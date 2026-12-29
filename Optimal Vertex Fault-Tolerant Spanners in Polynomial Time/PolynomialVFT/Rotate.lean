import PolynomialVFT.Spread
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


variable {t : ℕ} [NeZero t]

/-- On the first m complete blocks use an independently specified cyclic
translation. Leave the (possibly incomplete) suffix fixed. -/
def rotateRaw (w : Word m t) (x : ℕ) :=
  if h : x/t < m then t*(x/t)+((x : ZMod t)+w ⟨_,h⟩).val else x

theorem div_rotate (w : Word m t) (x : ℕ) : rotateRaw w x/t = x/t := by
  unfold rotateRaw
  split
  · rw [Nat.mul_add_div (NeZero.pos t),Nat.div_eq_of_lt (ZMod.val_lt _),add_zero]
  · rfl

omit [NeZero q] in
theorem bound_rotate (hm : m*t ≤ q) (w : Word m t) {x : ℕ} (hx : x < q) :
    rotateRaw w x < q := by
  by_cases h : x/t < m
  · apply lt_of_lt_of_le _ hm
    rw [← Nat.div_lt_iff_lt_mul (NeZero.pos t),div_rotate]
    exact h
  · simp [rotateRaw,h,hx]

theorem mod_rotate (w : Word m t) {x : ℕ} (h : x/t < m) :
    (rotateRaw w x : ZMod t) = (x : ZMod t)+w ⟨_,h⟩ := by
  rw [rotateRaw,dite_eq_left h,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,zero_add,ZMod.natCast_zmod_val]

theorem raw_inj (w : Word m t) : Function.Injective (rotateRaw w) := by
  intro x y he
  have hd : x/t = y/t := by rw [← div_rotate w x,he,div_rotate]
  by_cases hx : x/t < m
  · have hy := hd ▸ hx
    have hh := congrArg (fun n : ℕ => (n : ZMod t)) he
    rw [mod_rotate w hx,mod_rotate w hy,show (⟨_,hx⟩ : Fin m) = ⟨_,hy⟩ from Fin.ext hd] at hh
    have hz := congrArg ZMod.val (add_right_cancel hh)
    simp only [ZMod.val_natCast] at hz
    rw [← Nat.div_add_mod x t,hd,hz,Nat.div_add_mod]
  · have hy : ¬y/t < m := hd ▸ hx
    simpa [rotateRaw,hx,hy] using he

def rotate (w : Word m t) (x : ZMod q) : ZMod q := rotateRaw w x.val

theorem rotate_inj (hm : m*t ≤ q) (w : Word m t) :
    Function.Injective (rotate (q := q) w) := by
  intro x y he
  have hh := congrArg ZMod.val he
  rw [rotate,rotate,ZMod.val_natCast_of_lt (bound_rotate hm w x.val_lt),
    ZMod.val_natCast_of_lt (bound_rotate hm w y.val_lt)] at hh
  exact ZMod.val_injective _ (raw_inj w hh)

omit [NeZero q] in
theorem rotate_distinct (hm : m*t ≤ q) : Function.Injective (rotate (m := m) (t := t) (q := q)) := by
  intro w z he
  funext i
  have hx : i.val*t < q := (Nat.mul_lt_mul_of_pos_right i.isLt (NeZero.pos t)).trans_le hm
  have hz := congrArg ZMod.val (congrFun he ((i.val*t : ℕ) : ZMod q))
  rw [rotate,rotate,ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt (bound_rotate hm w hx),
    ZMod.val_natCast_of_lt (bound_rotate hm z hx)] at hz
  apply ZMod.val_injective
  simpa [rotateRaw,Nat.mul_div_cancel _ (NeZero.pos t),i.isLt] using hz

end Separate
end PolynomialVFT
