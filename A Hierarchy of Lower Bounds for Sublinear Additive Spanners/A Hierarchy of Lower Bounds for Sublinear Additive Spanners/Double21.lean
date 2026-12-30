import Dot21
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype

def both21 (w : Bridge F J) : ℕ × Site F J × Site F J :=
  match w.2.2 with
  | .inl a => (2*w.1.val,w.2.1,plus F w.2.1.1 a,w.2.1.2)
  | .inr b => (2*w.1.val+1,w.2.1,w.2.1.1,plus J w.2.1.2 b)

theorem bothInj (hl : 2≤l) : Function.Injective (both21 F J) := by
  rintro ⟨i,x,a|a⟩ ⟨j,y,b|b⟩ e <;> simp only [both21,Prod.mk.injEq] at e
  · obtain ⟨m,rfl,h,_⟩ := e
    exact Prod.ext (Fin.ext (by change i.val=j.val;omega)) (Prod.ext rfl (congrArg Sum.inl (letter F hl h)))
  · omega
  · omega
  obtain ⟨m,rfl,_,h⟩ := e
  exact Prod.ext (Fin.ext (by change i.val=j.val;omega)) (Prod.ext rfl (congrArg Sum.inr (letter J hl h)))

def candidates := chosen F F (Equiv.refl _) (Equiv.refl _) Finset.univ

theorem doubleCounts (hl : 2≤l) :
    card (Fin (2*l+1) × Site F F)=(2*l+1)*F.modulus^2 ∧
    (Finset.univ.image (both21 F F)).card=2*l*F.modulus^2*card (Label F) ∧
    (candidates F).card=(F.modulus*card (Label F))^2 := by
  rw [Finset.card_image_of_injective _ (bothInj F F hl),candidates,number _ _ _ _ hl]
  simp only [Site,Bridge,Finset.card_univ,card_prod,card_fin,card_sum]
  constructor
  · ring
  constructor <;> ring

theorem doubleBounds (hl : 2≤l) (h : F.modulus≤card (Label F)*D) :
    2*l*F.modulus^3 ≤ (Finset.univ.image (both21 F F)).card*D ∧
    (Finset.univ.image (both21 F F)).card ≤ 2*l*F.modulus^3 ∧
    (F.modulus^2)^2 ≤ (candidates F).card*D^2 := by
  obtain ⟨_,e,g⟩ := doubleCounts F hl
  rw [e,g,show 2*l*F.modulus^3=2*l*F.modulus^2*F.modulus by ring,
    mul_assoc (2*l*F.modulus^2),← mul_pow,mul_assoc F.modulus,pow_two F.modulus]
  have := letterBound F hl
  exact ⟨Nat.mul_le_mul_left _ h,Nat.mul_le_mul_left _ (by omega),
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _⟩

end Tower
end
