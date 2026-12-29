import Unlayered.RoundScale
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Annulus Grid Finset SimpleGraph
open scoped Classical
noncomputable section
variable {P : Param} (R : Setup P)

def address (a : P.Idx) : Fin P.c × Fin P.β := (P.stripe a.2,P.row a.1)
def vecO (a : P.Idx) := R.family.vec (address a)
def directions := R.family.all

theorem count : R.directions.card = P.c*P.β := R.family.cardinal

theorem address_inj : Function.Injective (address (P := P)) := by
  intro a b h
  exact Prod.ext (P.row.injective (Prod.mk.inj h).2) (P.stripe.injective (Prod.mk.inj h).1)

def matching : P.Idx ≃ ↥R.directions :=
  Equiv.ofBijective (fun a => ⟨R.vecO a, mem_image_of_mem _ (mem_univ (address a))⟩) (by
    constructor
    · intro a b h
      exact address_inj (R.family.injective (congrArg Subtype.val h))
    · rintro ⟨v,hv⟩
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hv
      refine ⟨(P.row.symm j,P.stripe.symm i),Subtype.ext ?_⟩
      change R.family.vec (P.stripe (P.stripe.symm i),P.row (P.row.symm j)) = _
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply])

theorem match_vec (v : ↥R.directions) : v.val = R.vecO (R.matching.symm v) :=
  congrArg Subtype.val (R.matching.apply_symm_apply v).symm

theorem stripe_iff (v : ↥R.directions) (i : Fin P.c) :
    v.val ∈ R.family.stripe i ↔ P.stripe (R.matching.symm v).2 = i := by
  rw [R.match_vec v]
  constructor
  · intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact (Prod.mk.inj (R.family.injective he.symm)).1
  · intro h
    exact mem_image.mpr ⟨P.row (R.matching.symm v).1,mem_univ _,by
      unfold vecO address;rw [h]⟩

/-- Proposition 5. A stripe is precisely a fiber of the inner direction. -/
theorem plug_iff (u v : ↥R.directions) :
    (R.matching.symm u).2 = (R.matching.symm v).2 ↔
    ∃ i, u.val ∈ R.family.stripe i ∧ v.val ∈ R.family.stripe i := by
  simp_rw [R.stripe_iff]
  constructor
  · intro h; exact ⟨_,rfl,congrArg P.stripe h.symm⟩
  · rintro ⟨_,h,h'⟩;exact P.stripe.injective (h.trans h'.symm)

theorem conditions {n : ℕ} (hn : 4*R.ro ≤ n) :
    Conditions n (2*n) R.ro R.directions := by
  refine ⟨by exact_mod_cast hn,?_,Unlayered.Base.strong_of_exposed ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have hf := R.family.fits i
    have hw : (R.ro : ℝ) ≤ 2*((R.family.vec i).1 : ℝ) := by
      rw [ro,Nat.cast_pow];exact hf.wide
    have hu : ((R.family.vec i).1 : ℝ) ≤ (R.ro : ℝ) := by
      rw [ro,Nat.cast_pow]
      apply le_of_sq_le_sq _ (by positivity)
      apply le_trans (le_add_of_nonneg_right (sq_nonneg ((R.family.vec i).2 : ℝ)))
      rw [← sq_length]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hf.outer 2
    refine ⟨by exact_mod_cast hw,by exact_mod_cast hu,hf.bend.2.1,?_⟩
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hf.bend.2.2 (by positivity)
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨_,_,R.family.support R.scale.large i⟩

def config {n : ℕ} (hn : 4*R.ro ≤ n) : Product.Config :=
  ⟨n,2*n,R.ro,R.directions,P.w,P.h,P.r,InnerGrid.W P.c,R.conditions hn,P.hi,
    R.matching.symm,4*P.m-1⟩

theorem connector_length {n : ℕ} (hn : 4*R.ro ≤ n) :
    (R.config hn).m+1 = 4*P.m := by
  change 4*P.m-1+1 = _
  have := P.mp
  omega

theorem volume {n : ℕ} (hn : 4*R.ro ≤ n) :
    (R.config hn).outer.card*(R.config hn).m ≤ (R.config hn).iw*(R.config hn).ih := by
  change R.directions.card*(4*P.m-1) ≤ P.w*P.h
  rw [R.count,mul_comm]
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos P.cp P.bp)).mp
  rw [subdivision (P := P)]
  exact Nat.sub_le .. 

theorem pairs {n : ℕ} (hn : 4*R.ro ≤ n) :
    (R.config hn).demands.card = R.ro/2 * n * (P.c*P.β) := by
  rw [(R.config hn).count]
  change R.ro/2*(2*n/2)*R.directions.card = _
  rw [R.count,show 2*n/2 = n by omega]

end
end Unlayered.Round.Setup
