import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import OnlineReachabilityPreservers.UniformSubfamilyCleaning

/-! Clipping and relative caps in density-maximizing incidence rectangles. -/

namespace OnlineReachabilityPreservers

/-- If a rectangle is densest for mass divided by the geometric mean of
its two support sizes, the CDF of either side obeys the square bound.
Clipping at twice the corresponding mean loses at most one eighth. -/
private theorem density_excess_le {mass covered fraction : ℝ} (positive : 0 < mass)
    (cdf : covered^2 ≤ mass^2*fraction) :
    covered-2*mass*fraction ≤ mass/8 := by
  apply (mul_le_mul_iff_left₀ positive).mp
  nlinarith only [cdf,sq_nonneg (4*covered-mass)]

/-- Removing a coordinate and losing at most four fifteenths of its
current average decreases the mass power no faster than support power. -/
private theorem peel_power_step {removedFraction : ℝ} (fits : removedFraction ≤ 1) :
    (1-removedFraction)^4 ≤ (1-(4/15:ℝ)*removedFraction)^15 := by
  have baseNonneg : 0 ≤ 1-removedFraction := sub_nonneg.mpr fits
  have concave : (1-removedFraction)^(4/15:ℝ) ≤ 1-(4/15:ℝ)*removedFraction := by
    simpa only [sub_eq_add_neg,mul_neg] using
      (rpow_one_add_le_one_add_mul_self (s := -removedFraction)
        (by linarith only [fits]) (by norm_num : (0:ℝ) ≤ 4/15) (by norm_num : (4/15:ℝ) ≤ 1))
  calc
    _ = ((1-removedFraction)^(4/15:ℝ))^(15:ℕ) := by
      rw [← Real.rpow_mul_natCast baseNonneg]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg baseNonneg _) concave _

/-- Clip the two sides with loss at most a quarter, then peel. The
normalized density bound prevents the resulting mass falling below
67/125 of the original densest rectangle. -/
private theorem density_peel_retains {relativeMass supportProduct : ℝ}
    (positive : 0 < relativeMass)
    (density : relativeMass^2 ≤ supportProduct)
    (invariant : (3/4:ℝ)^15 * supportProduct^4 ≤ relativeMass^15) :
    67/125 ≤ relativeMass := by
  have fourth := pow_le_pow_left₀ (sq_nonneg relativeMass) density 4
  have eighth : relativeMass^8 ≤ supportProduct^4 := by simpa only [← pow_mul] using fourth
  have scaled := (mul_le_mul_of_nonneg_left eighth (show 0 ≤ (3/4:ℝ)^15 by positivity)).trans invariant
  have power : (3/4:ℝ)^15 ≤ relativeMass^7 := by
    apply (mul_le_mul_iff_right₀ (show 0 < relativeMass^8 by positivity)).mp
    rw [← pow_add]
    simpa only [mul_comm, Nat.reduceAdd] using scaled
  exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) positive.le
    ((by norm_num : (67/125:ℝ)^7 ≤ (3/4:ℝ)^15).trans power)

/-- The retained fraction also pays for rounding the clipping threshold
up to an integer if the initial average is at least 100. -/
private theorem density_rounded_upper_cap {initial final degree : ℝ} (large : 100 ≤ initial)
    (retained : (67/125:ℝ)*initial ≤ final) (clipped : degree ≤ 2*initial+1) :
    degree ≤ (15/4:ℝ)*final := by
  linarith only [large,retained,clipped]

open Finset

variable {L R E U : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq E] [DecidableEq U]

def incidenceRectangle (S : Finset (L × R)) (A : Finset L) (B : Finset R) : Finset (L × R) :=
  S.filter fun e => e.1 ∈ A ∧ e.2 ∈ B

@[simp] theorem mem_incidenceRectangle {S : Finset (L × R)} {A : Finset L} {B : Finset R} {e : L × R} :
    e ∈ incidenceRectangle S A B ↔ e ∈ S ∧ e.1 ∈ A ∧ e.2 ∈ B := by
  simp [incidenceRectangle]

theorem incidenceRectangle_subset (S : Finset (L × R)) (A : Finset L) (B : Finset R) :
    incidenceRectangle S A B ⊆ S := filter_subset _ _

theorem incidenceRectangle_inside {S : Finset (L × R)} {A A' : Finset L} {B B' : Finset R}
    (left : A' ⊆ A) (right : B' ⊆ B) :
    incidenceRectangle (incidenceRectangle S A B) A' B' = incidenceRectangle S A' B' := by
  ext e
  simp only [mem_incidenceRectangle]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,left h.2.1,right h.2.2⟩,h.2⟩⟩

private noncomputable def incidenceRectangleScore (S : Finset (L × R)) (s t : ℕ)
    (A : Finset L) (B : Finset R) : ℝ :=
  ((incidenceRectangle S A B).card:ℝ)^s / ((A.card:ℝ)*(B.card:ℝ))^t

private theorem positive_rectangleScore {S : Finset (L × R)} {s t : ℕ} {A : Finset L} {B : Finset R}
    (nonempty : (incidenceRectangle S A B).Nonempty) :
    0 < incidenceRectangleScore S s t A B := by
  obtain ⟨x,on⟩ := nonempty
  have sides := (mem_incidenceRectangle.mp on).2
  have first : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,sides.1⟩)
  have second : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,sides.2⟩)
  have mass : (0:ℝ) < (incidenceRectangle S A B).card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,on⟩)
  unfold incidenceRectangleScore
  positivity

private theorem exists_optimal_incidenceRectangle (S : Finset (L × R)) {A : Finset L} {B : Finset R}
    (nonempty : (incidenceRectangle S A B).Nonempty) {s : ℕ} (power : 0 < s) (t : ℕ) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (incidenceRectangle S A' B').Nonempty ∧
      ∀ C ⊆ A, ∀ D ⊆ B, incidenceRectangleScore S s t C D ≤ incidenceRectangleScore S s t A' B' := by
  let choices := A.powerset ×ˢ B.powerset
  have original : (A,B) ∈ choices := by simp [choices]
  obtain ⟨⟨A',B'⟩,included,largest⟩ := exists_max_image choices
    (fun sides => incidenceRectangleScore S s t sides.1 sides.2) ⟨(A,B),original⟩
  have within := mem_product.mp included
  refine ⟨A',mem_powerset.mp within.1,B',mem_powerset.mp within.2,?_,?_⟩
  · by_contra! empty
    have better := (positive_rectangleScore (s := s) (t := t) nonempty).trans_le (largest (A,B) original)
    simp [incidenceRectangleScore,empty,zero_pow power.ne'] at better
  · intro C left D right
    exact largest (C,D) (mem_product.mpr ⟨mem_powerset.mpr left,mem_powerset.mpr right⟩)

omit [DecidableEq E] in
private theorem card_filter_projection (S : Finset E) (f : E → U) (A : Finset U) :
    (S.filter (fun e => f e ∈ A)).card = ∑ a ∈ A, projectionFiberCard S f a := by
  have count := card_eq_sum_card_fiberwise (f := f) (t := A) (s := S.filter (fun e => f e ∈ A))
    (fun _ h => (mem_filter.mp h).2)
  rw [count]
  apply sum_congr rfl
  intro a on
  apply congrArg card
  ext e
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ on⟩,h.2⟩⟩

/-- Clip each fiber independently. The selected incidences retain the
smaller of the original fiber size and the cap. -/
private theorem exists_projection_clip (S : Finset E) (f : E → U) (cap : ℕ) :
    ∃ T ⊆ S, ∀ a, projectionFiberCard T f a = min cap (projectionFiberCard S f a) := by
  classical
  have chooseFiber (a : U) : ∃ T ⊆ (S.filter (fun e => f e = a)),
      T.card = min cap (projectionFiberCard S f a) :=
    exists_subset_card_eq (min_le_right _ _)
  choose T within size using chooseFiber
  let clipped := (S.image f).biUnion T
  refine ⟨clipped,?_,?_⟩
  · intro e on
    obtain ⟨a,_,member⟩ := mem_biUnion.mp on
    exact (mem_filter.mp (within a member)).1
  · intro a
    have fiber : clipped.filter (fun e => f e = a) = T a := by
      ext e
      constructor
      · intro on
        obtain ⟨b,_,member⟩ := mem_biUnion.mp (mem_filter.mp on).1
        have same : b = a := ((mem_filter.mp (within b member)).2).symm.trans (mem_filter.mp on).2
        exact same ▸ member
      · intro on
        have orig := mem_filter.mp (within a on)
        have hit : a ∈ S.image f := orig.2 ▸ mem_image_of_mem f orig.1
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,hit,on⟩,orig.2⟩
    rw [projectionFiberCard,fiber,size]

omit [DecidableEq E] in
private theorem projection_clip_loss (S T : Finset E) (f : E → U) (cap : ℕ)
    (sub : T ⊆ S) (clipped : ∀ a, projectionFiberCard T f a = min cap (projectionFiberCard S f a)) :
    let heavy := (S.image f).filter (fun a => cap < projectionFiberCard S f a)
    S.card + heavy.card*cap = T.card + (S.filter (fun e => f e ∈ heavy)).card := by
  classical
  let heavy := (S.image f).filter (fun a => cap < projectionFiberCard S f a)
  have original : S.card = ∑ a ∈ S.image f, projectionFiberCard S f a := card_eq_sum_card_image f S
  have next : T.card = ∑ a ∈ S.image f, projectionFiberCard T f a :=
    card_eq_sum_card_fiberwise (fun _ on => mem_image_of_mem f (sub on))
  change S.card + heavy.card*cap = T.card + (S.filter (fun e => f e ∈ heavy)).card
  rw [original,next,card_filter_projection]
  have constant : (∑ _ ∈ heavy, cap) = heavy.card*cap := by simp
  rw [← constant]
  dsimp only [heavy]
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [clipped]
  by_cases large : cap < projectionFiberCard S f a
  · simp [large, min_eq_left large.le, add_comm]
  · simp [large, min_eq_right (Nat.le_of_not_gt large)]

private theorem projection_clip_keeps_seven_eighths (S : Finset E) (f : E → U) (A : Finset U)
    (cap : ℕ) (nonempty : S.Nonempty) (support : S.image f ⊆ A)
    (largeCap : 2*(S.card:ℝ)/A.card ≤ cap)
    (density : ∀ C ⊆ A, ((S.filter fun e => f e ∈ C).card:ℝ)^2 ≤
      (S.card:ℝ)^2*((C.card:ℝ)/A.card)) :
    ∃ T ⊆ S, (∀ a, projectionFiberCard T f a ≤ cap) ∧ (7/8:ℝ)*S.card ≤ T.card := by
  classical
  obtain ⟨T,sub,clip⟩ := exists_projection_clip S f cap
  refine ⟨T,sub,fun a => (clip a).trans_le (min_le_left _ _),?_⟩
  let heavy := (S.image f).filter (fun a => cap < projectionFiberCard S f a)
  have heavySub : heavy ⊆ A := (filter_subset ..).trans support
  have price := density_excess_le (Nat.cast_pos.mpr (card_pos.mpr nonempty)) (density heavy heavySub)
  have scale := mul_le_mul_of_nonneg_left largeCap (show 0 ≤ (heavy.card:ℝ) by positivity)
  have scale' : 2*(S.card:ℝ)*((heavy.card:ℝ)/A.card) ≤ (heavy.card:ℝ)*cap := calc
    _ = (heavy.card:ℝ)*(2*(S.card:ℝ)/A.card) := by ring
    _ ≤ _ := scale
  have exactCost : (S.card:ℝ) + (heavy.card:ℝ)*cap = (T.card:ℝ) + (S.filter (fun e => f e ∈ heavy)).card := by
    exact_mod_cast projection_clip_loss S T f cap sub clip
  linarith only [price,scale',exactCost]

/-- At a maximum of squared mass divided by support product, every
subrectangle has the corresponding squared-density bound. -/
private theorem rectangle_square_bound {S : Finset (L × R)} {A : Finset L} {B : Finset R}
    (optimal : ∀ C ⊆ A, ∀ D ⊆ B,
      incidenceRectangleScore S 2 1 C D ≤ incidenceRectangleScore S 2 1 A B)
    (C : Finset L) (left : C ⊆ A) (D : Finset R) (right : D ⊆ B) :
    ((incidenceRectangle (incidenceRectangle S A B) C D).card:ℝ)^2 ≤
      ((incidenceRectangle S A B).card:ℝ)^2 * ((C.card:ℝ)/A.card)*((D.card:ℝ)/B.card) := by
  rw [incidenceRectangle_inside left right]
  by_cases empty : incidenceRectangle S C D = ∅
  · rw [empty]
    simp only [card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · obtain ⟨x,on⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨_,xc,xd⟩ := mem_incidenceRectangle.mp on
    have a : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,left xc⟩)
    have b : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,right xd⟩)
    have c : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,xc⟩)
    have d : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,xd⟩)
    have compare := optimal C left D right
    simp only [incidenceRectangleScore,pow_one] at compare
    have cross := (div_le_div_iff₀ (mul_pos c d) (mul_pos a b)).mp compare
    apply (mul_le_mul_iff_right₀ (mul_pos a b)).mp
    convert cross using 1
    · ring
    · rw [div_eq_mul_inv,div_eq_mul_inv]
      calc
        _ = ((incidenceRectangle S A B).card:ℝ)^2 * ((C.card:ℝ)*(D.card:ℝ)) *
            (((A.card:ℝ)*(A.card:ℝ)⁻¹)*((B.card:ℝ)*(B.card:ℝ)⁻¹)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ a.ne',mul_inv_cancel₀ b.ne',one_mul,mul_one]

/-- In a maximum-density rectangle, clipping each side at the ceiling
of twice its mean preserves at least three quarters of the incidences. -/
theorem exists_maximum_density_rectangle_with_clipping (S : Finset (L × R))
    {A : Finset L} {B : Finset R} (present : (incidenceRectangle S A B).Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      let rectangle := incidenceRectangle S A' B'
      rectangle.Nonempty ∧
      ((incidenceRectangle S A B).card:ℝ)^2 / ((A.card:ℝ)*(B.card:ℝ)) ≤
        (rectangle.card:ℝ)^2 / ((A'.card:ℝ)*(B'.card:ℝ)) ∧
      (∀ C ⊆ A', ∀ D ⊆ B',
        ((incidenceRectangle rectangle C D).card:ℝ)^2 ≤
          (rectangle.card:ℝ)^2 * ((C.card:ℝ)/A'.card)*((D.card:ℝ)/B'.card)) ∧
      ∃ clipped ⊆ rectangle,
        (3/4:ℝ)*rectangle.card ≤ clipped.card ∧
        (∀ a, projectionFiberCard clipped Prod.fst a ≤ ⌈2*(rectangle.card:ℝ)/A'.card⌉₊) ∧
        (∀ b, projectionFiberCard clipped Prod.snd b ≤ ⌈2*(rectangle.card:ℝ)/B'.card⌉₊) := by
  classical
  obtain ⟨A',aSub,B',bSub,nonempty,optimal⟩ := exists_optimal_incidenceRectangle S present (s := 2) (by decide) 1
  let P := incidenceRectangle S A' B'
  have square := rectangle_square_bound (S := S)
    (fun C cSub D dSub => optimal C (cSub.trans aSub) D (dSub.trans bSub))
  have aSupport : P.image Prod.fst ⊆ A' := by
    intro a on
    obtain ⟨e,member,rfl⟩ := mem_image.mp on
    exact (mem_incidenceRectangle.mp member).2.1
  have bSupport : P.image Prod.snd ⊆ B' := by
    intro b on
    obtain ⟨e,member,rfl⟩ := mem_image.mp on
    exact (mem_incidenceRectangle.mp member).2.2
  obtain ⟨x,on⟩ := nonempty
  have aPos : (0:ℝ) < A'.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,(mem_incidenceRectangle.mp on).2.1⟩)
  have bPos : (0:ℝ) < B'.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,(mem_incidenceRectangle.mp on).2.2⟩)
  have aDensity (C : Finset L) (fits : C ⊆ A') :
      ((P.filter fun e => e.1 ∈ C).card:ℝ)^2 ≤ (P.card:ℝ)^2*((C.card:ℝ)/A'.card) := by
    have equate : P.filter (fun e => e.1 ∈ C) = incidenceRectangle P C B' := by
      ext e
      simp only [mem_filter,mem_incidenceRectangle]
      exact ⟨fun h => ⟨h.1,h.2,(mem_incidenceRectangle.mp h.1).2.2⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [equate]
    simpa only [div_self bPos.ne',mul_one] using square C fits B' (Subset.rfl)
  have bDensity (D : Finset R) (fits : D ⊆ B') :
      ((P.filter fun e => e.2 ∈ D).card:ℝ)^2 ≤ (P.card:ℝ)^2*((D.card:ℝ)/B'.card) := by
    have equate : P.filter (fun e => e.2 ∈ D) = incidenceRectangle P A' D := by
      ext e
      simp only [mem_filter,mem_incidenceRectangle]
      exact ⟨fun h => ⟨h.1,(mem_incidenceRectangle.mp h.1).2.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [equate]
    simpa only [div_self aPos.ne',mul_one] using square A' (Subset.rfl) D fits
  obtain ⟨U,uSub,uCap,uMass⟩ := projection_clip_keeps_seven_eighths P Prod.fst A' _
    ⟨x,on⟩ aSupport (Nat.le_ceil _) aDensity
  obtain ⟨V,vSub,vCap,vMass⟩ := projection_clip_keeps_seven_eighths P Prod.snd B' _
    ⟨x,on⟩ bSupport (Nat.le_ceil _) bDensity
  refine ⟨A',aSub,B',bSub,⟨x,on⟩,?_,square,U ∩ V,inter_subset_left.trans uSub,?_,?_,?_⟩
  · simpa only [incidenceRectangleScore,pow_one] using optimal A Subset.rfl B Subset.rfl
  · have sum : ((U ∩ V).card:ℝ) + (U ∪ V).card = (U.card:ℝ) + V.card := by
      exact_mod_cast card_inter_add_card_union U V
    have union : ((U ∪ V).card:ℝ) ≤ P.card := by exact_mod_cast card_le_card (union_subset uSub vSub)
    linarith only [sum,union,uMass,vMass]
  · intro a
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (uCap a)
  · intro b
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (vCap b)

private theorem score_strictly_improves_of_small_fiber {mass loss count other : ℝ}
    (massPos : 0 < mass) (otherPos : 0 < other) (countLarge : 1 < count)
    (small : loss < (4/15:ℝ)*mass/count) :
    mass^15/(count*other)^4 < (mass-loss)^15/((count-1)*other)^4 := by
  have countPos : 0 < count := by linarith only [countLarge]
  have lossRatio : loss/mass < (4/15:ℝ)*(1/count) := by
    apply (div_lt_iff₀ massPos).mpr
    convert small using 1
    ring
  have improves : 1-(4/15:ℝ)*(1/count) < (mass-loss)/mass := by
    rw [sub_div,div_self massPos.ne']
    linarith only [lossRatio]
  have fractionLe : (1:ℝ)/count ≤ 1 := (one_div_le_one_div_of_le (by norm_num) countLarge.le).trans_eq
    (by norm_num)
  have step := peel_power_step fractionLe
  have strict : ((count-1)/count)^4 < ((mass-loss)/mass)^15 := by
    rw [sub_div,div_self countPos.ne']
    apply step.trans_lt
    exact pow_lt_pow_left₀ improves (by linarith only [fractionLe]) (by decide : 15 ≠ 0)
  have cross := (div_lt_div_iff₀ (pow_pos countPos 4) (pow_pos massPos 15)).mp
    (by simpa only [div_pow] using strict)
  apply (div_lt_div_iff₀ (pow_pos (mul_pos countPos otherPos) 4)
    (pow_pos (mul_pos (sub_pos.mpr countLarge) otherPos) 4)).mpr
  simp only [mul_pow, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by simpa only [mul_comm] using cross) (pow_pos otherPos 4)

private theorem min_fiber_of_power_optimum {S : Finset E} (f : E → U) (A : Finset U) (other : ℝ)
    (massPos : 0 < S.card) (otherPos : 0 < other) (support : ∀ e ∈ S, f e ∈ A)
    (optimal : ∀ a ∈ A,
      ((S.filter fun e => f e ≠ a).card:ℝ)^15 / (((A.erase a).card:ℝ)*other)^4 ≤
        (S.card:ℝ)^15 / ((A.card:ℝ)*other)^4) :
    ∀ a ∈ A, (4/15:ℝ)*(S.card:ℝ)/A.card ≤ projectionFiberCard S f a := by
  classical
  intro a on
  by_contra! small
  let remain := S.filter fun e => f e ≠ a
  have part : remain = S \ S.filter (fun e => f e = a) := by
    ext e
    simp only [remain,mem_filter,mem_sdiff]
    tauto
  have massSplit : (remain.card:ℝ)+(projectionFiberCard S f a:ℝ) = S.card := by
    rw [part,projectionFiberCard]
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun e => f e = a) S)
  have countPos : 0 < A.card := card_pos.mpr ⟨a,on⟩
  have oneLe : (1:ℝ) ≤ A.card := by exact_mod_cast countPos
  have lossLess : (projectionFiberCard S f a:ℝ) < S.card := calc
    _ < (4/15:ℝ)*(S.card:ℝ)/A.card := small
    _ ≤ (4/15:ℝ)*S.card := div_le_self (by positivity) oneLe
    _ < _ := by
      have positive : (0:ℝ) < S.card := by exact_mod_cast massPos
      linarith only [positive]
  have remaining : 0 < remain.card := by exact_mod_cast (show (0:ℝ) < remain.card by linarith only [lossLess,massSplit])
  obtain ⟨e,member⟩ := card_pos.mp remaining
  have hit := mem_filter.mp member
  have live : 0 < (A.erase a).card := card_pos.mpr ⟨f e,mem_erase.mpr ⟨hit.2,support e hit.1⟩⟩
  have removed : ((A.erase a).card:ℝ) = (A.card:ℝ)-1 := by
    rw [card_erase_of_mem on,Nat.cast_sub countPos,Nat.cast_one]
  have enough : 1 < (A.card:ℝ) := by
    have positive : (0:ℝ) < (A.erase a).card := by exact_mod_cast live
    linarith only [removed,positive]
  have nextMass : (remain.card:ℝ) = (S.card:ℝ)-projectionFiberCard S f a := by linarith only [massSplit]
  have bound := optimal a on
  change (remain.card:ℝ)^15 / (((A.erase a).card:ℝ)*other)^4 ≤ _ at bound
  rw [removed,nextMass] at bound
  exact (not_lt_of_ge bound) (score_strictly_improves_of_small_fiber (by exact_mod_cast massPos)
    otherPos enough small)

private theorem power_optimum_lower_caps (S : Finset (L × R)) {A₀ : Finset L} {B₀ : Finset R}
    {A : Finset L} {B : Finset R} (left : A ⊆ A₀) (right : B ⊆ B₀)
    (present : (incidenceRectangle S A B).Nonempty)
    (optimal : ∀ C ⊆ A₀, ∀ D ⊆ B₀,
      incidenceRectangleScore S 15 4 C D ≤ incidenceRectangleScore S 15 4 A B) :
    let T := incidenceRectangle S A B
    (∀ a ∈ A, (4/15:ℝ)*(T.card:ℝ)/A.card ≤ projectionFiberCard T Prod.fst a) ∧
    (∀ b ∈ B, (4/15:ℝ)*(T.card:ℝ)/B.card ≤ projectionFiberCard T Prod.snd b) := by
  let T := incidenceRectangle S A B
  obtain ⟨x,on⟩ := present
  have apos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,(mem_incidenceRectangle.mp on).2.1⟩)
  have bpos : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,(mem_incidenceRectangle.mp on).2.2⟩)
  constructor
  · refine min_fiber_of_power_optimum Prod.fst A B.card (card_pos.mpr ⟨x,on⟩) bpos
      (fun _ e => (mem_incidenceRectangle.mp e).2.1) ?_
    intro a _
    have eq : T.filter (fun e => e.1 ≠ a) = incidenceRectangle S (A.erase a) B := by
      ext e
      simp only [T,mem_filter,mem_incidenceRectangle,mem_erase]
      tauto
    rw [eq]
    exact optimal (A.erase a) ((erase_subset ..).trans left) B right
  · refine min_fiber_of_power_optimum Prod.snd B A.card (card_pos.mpr ⟨x,on⟩) apos
      (fun _ e => (mem_incidenceRectangle.mp e).2.2) ?_
    intro b _
    have eq : T.filter (fun e => e.2 ≠ b) = incidenceRectangle S A (B.erase b) := by
      ext e
      simp only [T,mem_filter,mem_incidenceRectangle,mem_erase]
      tauto
    rw [eq]
    simpa only [incidenceRectangleScore,mul_comm] using
      optimal A left (B.erase b) ((erase_subset ..).trans right)

private theorem power_optimum_retains {mass clipped kept oldSide newSide : ℝ}
    (massPos : 0 < mass) (keptPos : 0 < kept) (oldPos : 0 < oldSide) (newPos : 0 < newSide)
    (clipBound : (3/4:ℝ)*mass ≤ clipped)
    (density : kept^2 ≤ mass^2*(newSide/oldSide))
    (dominates : clipped^15/oldSide^4 ≤ kept^15/newSide^4) :
    (67/125:ℝ)*mass ≤ kept := by
  apply (le_div_iff₀ massPos).mp
  refine density_peel_retains (supportProduct := newSide/oldSide) (div_pos keptPos massPos) ?_ ?_
  · rw [div_pow kept mass]
    exact (div_le_iff₀ (pow_pos massPos _)).mpr (by simpa only [mul_comm] using density)
  · rw [div_pow newSide oldSide,div_pow kept mass,← mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos oldPos 4) (pow_pos massPos 15)).mpr
    have power := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4:ℝ)*mass) clipBound 15
    rw [mul_pow] at power
    calc
      _ = (((3/4:ℝ)^15)*mass^15)*newSide^4 := by ring
      _ ≤ clipped^15*newSide^4 := mul_le_mul_of_nonneg_right power (by positivity)
      _ ≤ _ := (div_le_div_iff₀ (pow_pos oldPos 4) (pow_pos newPos 4)).mp dominates

private theorem relative_cap_of_clipped_support {oldMass newMass oldSide newSide size : ℝ}
    (oldNonneg : 0 ≤ oldMass) (newPos : 0 < newSide) (support : newSide ≤ oldSide)
    (large : 100 ≤ oldMass/oldSide) (retains : (67/125:ℝ)*oldMass ≤ newMass)
    (cap : size ≤ 2*(oldMass/oldSide)+1) :
    size ≤ (15/4:ℝ)*(newMass/newSide) := by
  apply density_rounded_upper_cap large _ cap
  calc
    _ = ((67/125:ℝ)*oldMass)/oldSide := by rw [mul_div_assoc]
    _ ≤ ((67/125:ℝ)*oldMass)/newSide :=
      div_le_div_of_nonneg_left (by positivity) newPos support
    _ ≤ _ := div_le_div_of_nonneg_right retains newPos.le

omit [DecidableEq E] in
private theorem projection_relative_cap {P clipped kept : Finset E} (sub : kept ⊆ clipped)
    (f : E → U) (a : U) (oldCount newCount : ℕ)
    (positive : (0:ℝ) < newCount) (side : (newCount:ℝ) ≤ oldCount)
    (large : 100 ≤ (P.card:ℝ)/oldCount) (retained : (67/125:ℝ)*P.card ≤ kept.card)
    (bounded : projectionFiberCard clipped f a ≤ ⌈2*(P.card:ℝ)/oldCount⌉₊) :
    (projectionFiberCard kept f a:ℝ) ≤ (15/4:ℝ)*((kept.card:ℝ)/newCount) := by
  apply relative_cap_of_clipped_support (by positivity) positive side large retained
  have monotone : projectionFiberCard kept f a ≤ projectionFiberCard clipped f a :=
    card_le_card (filter_subset_filter _ sub)
  have fiber : (projectionFiberCard kept f a:ℝ) ≤ ⌈2*(P.card:ℝ)/oldCount⌉₊ := by
    exact_mod_cast monotone.trans bounded
  have rounding := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(P.card:ℝ)/oldCount)).le
  exact fiber.trans (by simpa only [mul_div_assoc] using rounding)

/-- After clipping both sides of a density maximizer, optimize a
different mass-to-support ratio to get both lower caps. When the two
starting means are at least 100, the upper caps follow by retention. -/
theorem clipped_density_rectangle_relative_caps (P clipped : Finset (L × R))
    (A : Finset L) (B : Finset R) (present : P.Nonempty) (clippedSub : clipped ⊆ P)
    (support : ∀ e ∈ P, e.1 ∈ A ∧ e.2 ∈ B)
    (square : ∀ C ⊆ A, ∀ D ⊆ B,
      ((incidenceRectangle P C D).card:ℝ)^2 ≤
        (P.card:ℝ)^2 * ((C.card:ℝ)/A.card)*((D.card:ℝ)/B.card))
    (clipRetains : (3/4:ℝ)*P.card ≤ clipped.card)
    (aCap : ∀ a, projectionFiberCard clipped Prod.fst a ≤ ⌈2*(P.card:ℝ)/A.card⌉₊)
    (bCap : ∀ b, projectionFiberCard clipped Prod.snd b ≤ ⌈2*(P.card:ℝ)/B.card⌉₊)
    (aLarge : 100 ≤ (P.card:ℝ)/A.card) (bLarge : 100 ≤ (P.card:ℝ)/B.card) :
    ∃ C ⊆ A, ∃ D ⊆ B,
      let kept := incidenceRectangle clipped C D
      (67/125:ℝ)*P.card ≤ kept.card ∧
      (∀ a ∈ C, (4/15:ℝ)*(kept.card:ℝ)/C.card ≤ projectionFiberCard kept Prod.fst a ∧
        (projectionFiberCard kept Prod.fst a:ℝ) ≤ (15/4:ℝ)*((kept.card:ℝ)/C.card)) ∧
      (∀ b ∈ D, (4/15:ℝ)*(kept.card:ℝ)/D.card ≤ projectionFiberCard kept Prod.snd b ∧
        (projectionFiberCard kept Prod.snd b:ℝ) ≤ (15/4:ℝ)*((kept.card:ℝ)/D.card)) := by
  classical
  have start : incidenceRectangle clipped A B = clipped := by
    ext e
    rw [mem_incidenceRectangle]
    exact ⟨And.left, fun on => ⟨on,support e (clippedSub on)⟩⟩
  have massPos : (0:ℝ) < P.card := Nat.cast_pos.mpr (card_pos.mpr present)
  have clipPos : (0:ℝ) < clipped.card := (by positivity : 0 < (3/4:ℝ)*P.card).trans_le clipRetains
  have clipPresent : (incidenceRectangle clipped A B).Nonempty := by
    rw [start]
    exact card_pos.mp (by exact_mod_cast clipPos)
  obtain ⟨C,cSub,D,dSub,keptPresent,optimal⟩ := exists_optimal_incidenceRectangle clipped clipPresent
    (s := 15) (by decide) 4
  let kept := incidenceRectangle clipped C D
  obtain ⟨aLower,bLower⟩ := power_optimum_lower_caps clipped cSub dSub keptPresent optimal
  obtain ⟨x,on⟩ := keptPresent
  obtain ⟨_,xc,xd⟩ := mem_incidenceRectangle.mp on
  have cPos : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,xc⟩)
  have dPos : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x.2,xd⟩)
  have cLe : (C.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card cSub
  have dLe : (D.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card dSub
  have aPos := cPos.trans_le cLe
  have bPos := dPos.trans_le dLe
  have keptPos : (0:ℝ) < kept.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,on⟩)
  have dominates := optimal A Subset.rfl B Subset.rfl
  simp only [incidenceRectangleScore,start] at dominates
  have onP : kept ⊆ incidenceRectangle P C D := by
    intro e on
    obtain ⟨on,c,d⟩ := mem_incidenceRectangle.mp on
    exact mem_incidenceRectangle.mpr ⟨clippedSub on,c,d⟩
  have keptLe : (kept.card:ℝ) ≤ (incidenceRectangle P C D).card := by exact_mod_cast card_le_card onP
  have density := (pow_le_pow_left₀ keptPos.le keptLe 2).trans (square C cSub D dSub)
  have density' : (kept.card:ℝ)^2 ≤ (P.card:ℝ)^2*(((C.card:ℝ)*(D.card:ℝ))/((A.card:ℝ)*(B.card:ℝ))) := by
    rw [← div_mul_div_comm,← mul_assoc]
    exact density
  have retained : (67/125:ℝ)*P.card ≤ kept.card := power_optimum_retains massPos keptPos
    (mul_pos aPos bPos) (mul_pos cPos dPos)
    clipRetains density' dominates
  have keptSub : kept ⊆ clipped := incidenceRectangle_subset _ _ _
  refine ⟨C,cSub,D,dSub,retained,?_,?_⟩
  · intro a on
    exact ⟨aLower a on,projection_relative_cap keptSub Prod.fst a A.card C.card
      cPos cLe aLarge retained (aCap a)⟩
  · intro b on
    exact ⟨bLower b on,projection_relative_cap keptSub Prod.snd b B.card D.card
      dPos dLe bLarge retained (bCap b)⟩

end OnlineReachabilityPreservers
