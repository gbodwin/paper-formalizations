import PathDiscrepancy.FairSigns

/-! The same finite Hoeffding premise suffices for the existential
and uniform sign versions, including the empty support. -/
namespace PathDiscrepancy
open Finset
universe u

theorem seed_injective {X : Type u} [DecidableEq X] (F : Finset X) :
    Function.Injective (extendSeed F) := by
  intro b c e
  funext x
  simpa [extendSeed,x.property] using congrFun e x.val

theorem uniform_support (h : UniformTail.{u}) : SignTail.{u} := by
  classical
  intro X F
  let Ω := (univ : Finset (Seed F)).image (extendSeed F)
  have eq : Ω.card = 2^F.card := (card_image_of_injective _ (seed_injective F)).trans (seed_count F)
  refine ⟨Ω,card_pos.mp (eq.symm ▸ Nat.two_pow_pos F.card : 0 < Ω.card),?_⟩
  intro T sub a bounded r
  rw [eq]
  let badSeeds := univ.filter (fun b : Seed F =>
    2*T.card*r < (signedSum T a (extendSeed F b)).natAbs^2)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card (t := badSeeds.image (extendSeed F)) ?_)) ?_
  · intro c hc
    obtain ⟨m,bad⟩ := mem_filter.mp hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,bad⟩,rfl⟩
  exact (Nat.mul_le_mul_left _ card_image_le).trans (h F T sub a bounded r)

end PathDiscrepancy
