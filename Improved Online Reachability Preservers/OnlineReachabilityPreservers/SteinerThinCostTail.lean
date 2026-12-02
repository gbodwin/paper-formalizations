import Mathlib.Algebra.BigOperators.Ring.Finset
import OnlineReachabilityPreservers.SteinerThinRound

/-! An exponential tail bound for the size of the independently rounded graph. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V : Type*} [LinearOrder V]

/-- The finite threshold vectors for which the rounded graph exceeds a cost bound. -/
noncomputable def roundedThinAbove (G : Arcs V) (factor : ℕ) (load : CutLoads V) (B : ℝ) :
    Finset (ThinSample G) := by
  classical
  exact univ.filter fun sample => B < (roundedThinArcs G factor load sample).card

/-- An exponential bound on the rounded edge count, using the same uniform
threshold vector as the expected cost proof. -/
theorem roundedThin_cost_tail (G : Arcs V) (factor : ℕ) (load : CutLoads V) (B : ℝ)
    (hm : 0<G.card) :
    thinProbability G (roundedThinAbove G factor load B) ≤
      Real.exp ((Real.exp 1-1)*((factor:ℝ)*(cutMass G load:ℝ)/(G.card:ℝ))-B) := by
  classical
  let m := G.card
  let q := (m:ℝ)^m
  let threshold (e : G) := factor*2^(load e.val)
  let includeArc (e : G) (x : Fin m) : ℝ := if (x:ℕ)<threshold e then 1 else 0
  let weight (e : G) (x : Fin m) := Real.exp (includeArc e x)
  let avg (e : G) := (∑ x : Fin m, weight e x)/(m:ℝ)
  let H := roundedThinArcs G factor load
  let scale := Real.exp 1-1
  let u (e : V × V) := scale*((factor:ℝ)*2^(load e)/(m:ℝ))
  have m0 : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have q0 : 0<q := pow_pos m0 _
  have scale0 : 0≤scale := by
    dsimp [scale]
    linarith only [Real.add_one_le_exp (1:ℝ)]
  have size (s : ThinSample G) : ((H s).card:ℝ) = ∑ e : G, includeArc e (s e) := by
    change ((roundedThinArcs G factor load s).card:ℝ)=_
    rw [roundedThinArcs,card_image_of_injective _ Subtype.val_injective]
    dsimp [includeArc,threshold]
    rw [← sum_filter,attach_eq_univ]
    simp only [sum_const,nsmul_eq_mul,mul_one]
  have mass (e : G) : avg e = 1+scale*((min m (threshold e):ℕ):ℝ)/(m:ℝ) := by
    let selected := lowThreshold m (threshold e)
    have feature (x : Fin m) : weight e x = 1+(if x∈selected then scale else 0) := by
      by_cases fits : (x:ℕ)<threshold e
      · simp [weight,includeArc,selected,lowThreshold,fits,scale]
      · simp [weight,includeArc,selected,lowThreshold,fits]
    dsimp [avg]
    rw [sum_congr rfl (fun x _ => feature x),sum_add_distrib,← sum_filter]
    have count : (univ.filter fun x : Fin m => x∈selected).card = min m (threshold e) := by
      simpa only [filter_mem_eq_inter,univ_inter,selected] using lowThreshold_card m (threshold e)
    simp only [sum_const,nsmul_eq_mul,mul_one,count,card_univ,Fintype.card_fin]
    field_simp
  have moment : (∑ s : ThinSample G, Real.exp (H s).card)/q ≤
      Real.exp (scale*((factor:ℝ)*(cutMass G load:ℝ)/(m:ℝ))) := by
    have product : (∑ s : ThinSample G, Real.exp (H s).card)/q = ∏ e : G, avg e := by
      simp only [size,Real.exp_sum]
      change ((∑ s : ThinSample G, ∏ e : G, weight e (s e))/q) =
        ∏ e : G, (∑ x : Fin m, weight e x)/(m:ℝ)
      rw [← Fintype.prod_sum weight,prod_div_distrib,prod_const,card_univ,Fintype.card_coe]
    have bound (e : G) : avg e ≤ Real.exp (u e.val) := by
      rw [mass]
      apply le_trans _ (Real.add_one_le_exp (u e.val))
      have caps : ((min m (threshold e):ℕ):ℝ) ≤ (threshold e:ℝ) := by exact_mod_cast min_le_right m (threshold e)
      have le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left caps scale0) m0.le
      have exactRate : scale*(threshold e:ℝ)/(m:ℝ) = u e.val := by
        push_cast [threshold,u]
        ring
      rw [exactRate] at le
      linarith only [le]
    have sumRates :
        (∑ e : G, u e.val)=scale*((factor:ℝ)*(cutMass G load:ℝ)/(m:ℝ)) := by
      rw [← Finset.sum_subtype G (fun _ => Iff.rfl) u]
      change (∑ e ∈ G, scale*((factor:ℝ)*2^(load e)/(m:ℝ)))=_
      rw [cutMass,Nat.cast_sum,mul_sum,sum_div,mul_sum]
      simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [product,← sumRates,Real.exp_sum]
    exact prod_le_prod₀ (fun e _ => div_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) m0.le)
      (fun e _ => bound e)
  let event := roundedThinAbove G factor load B
  have booked (s : ThinSample G) : (if s∈event then Real.exp B else 0)≤Real.exp (H s).card := by
    by_cases present : s∈event
    · rw [ite_eq_left present]
      exact Real.exp_le_exp.mpr (mem_filter.mp present).2.le
    · rw [ite_eq_right present]
      exact (Real.exp_pos _).le
  have summed : (∑ s : ThinSample G, if s∈event then Real.exp B else 0) =
      (event.card:ℝ)*Real.exp B := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  have mgf : ((event.card:ℝ)/q)*Real.exp B≤(∑ s : ThinSample G, Real.exp (H s).card)/q := by
    have bound : (∑ s : ThinSample G, if s∈event then Real.exp B else 0) ≤
        ∑ s : ThinSample G, Real.exp (H s).card := sum_le_sum fun s _ => booked s
    rw [summed] at bound
    rw [← mul_div_right_comm]
    exact div_le_div_of_nonneg_right bound q0.le
  change (event.card:ℝ)/q ≤ _
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos B)).mpr (mgf.trans moment)

end OnlineReachabilityPreservers
