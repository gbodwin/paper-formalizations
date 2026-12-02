import OnlineReachabilityPreservers.SteinerThinModuloSampling
import OnlineReachabilityPreservers.SteinerUnaryThinServiceSimpleGraphs

/-! Apply the finite fair-bit law to the checked native simple-route output. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators

private abbrev NativeSimpleBits {n : ℕ} (G : Arcs (Fin n)) := G → Fin (thinModuloWidth G.card) → Bool

/-- The selected native graph rows for a supplied fixed array of fair bits. -/
def steinerUnaryThinServiceSimpleFairRows {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ)
    (bits : NativeSimpleBits G) (arrivals : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  steinerUnaryThinServiceSimpleRows G cutoff (thinThresholdsFromFairBits G bits) arrivals

/-- The checked native graph output retains the simple-route guarantees with a polynomial bit budget. -/
theorem theorem19_thin_native_simple_routes_fair_bits {n : ℕ} (G Z : Arcs (Fin n)) (sub : Z⊆G) (cutoff : ℕ)
    (requests : List (Fin n × Fin n))
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices G d).card≤cutoff)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let output (bits : NativeSimpleBits G) (D : List (Fin n × Fin n)) :=
      (steinerUnaryThinServiceSimpleFairRows G cutoff bits D).toFinset
    let factor := thinRoundingFactor n (min n cutoff)
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    G.card*thinModuloWidth G.card≤2*G.card^2 ∧
    (∀ bits D, D<+:requests → output bits D⊆G ∧ Preserves G (output bits D) D) ∧
    (∀ bits D E, D<+:E → E<+:requests → output bits D⊆output bits E) ∧
    (∑ bits : NativeSimpleBits G, ((output bits requests).card:ℝ))/(Fintype.card (NativeSimpleBits G):ℝ)≤
      Real.exp 1*(((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card) ∧
    finiteProbability (univ.filter fun bits => target<(output bits requests).card)≤Real.exp 1*(2/(n:ℝ)^2) := by
  classical
  intro output factor target
  let uniform (sample : ThinSample G) (D : List (Fin n × Fin n)) :=
    (steinerUnaryThinServiceSimpleRows G cutoff sample D).toFinset
  let decode (bits : NativeSimpleBits G) := thinThresholdsFromFairBits G bits
  have identical (bits : NativeSimpleBits G) (D : List (Fin n × Fin n)) :
      output bits D=uniform (decode bits) D := rfl
  obtain ⟨valid,grows,mean,tail⟩ := theorem19_thin_native_simple_routes G Z sub cutoff requests thin feasible
  refine ⟨thinModuloBudget_polynomial G.card,?_,?_,?_⟩
  · intro bits D part
    rw [identical]
    exact valid (decode bits) D part
  · intro bits D E part on
    rw [identical,identical]
    exact grows (decode bits) D E part on
  by_cases hasArcs : 0<G.card
  · constructor
    · simp only [identical]
      exact (thinFairBitMean_le G (fun sample => ((uniform sample requests).card:ℝ))
        (fun _ => Nat.cast_nonneg _) hasArcs).trans
          (mul_le_mul_of_nonneg_left mean (Real.exp_nonneg 1))
    · let event := univ.filter fun sample : ThinSample G => target<(uniform sample requests).card
      have pullback :
          (univ.filter fun bits => target<(output bits requests).card)=thinFairBitPreimage G event := by
        ext bits
        simp only [thinFairBitPreimage,event,mem_filter,mem_univ,true_and,identical,decode]
      rw [pullback]
      exact (thinFairBitProbability_le G event hasArcs).trans
        (mul_le_mul_of_nonneg_left tail (Real.exp_nonneg 1))
  · have zero (bits : NativeSimpleBits G) : (output bits requests).card=0 := by
      rw [identical]
      have bounded := card_le_card (valid (decode bits) requests List.prefix_rfl).1
      change (uniform (decode bits) requests).card≤G.card at bounded
      omega
    constructor
    · simp only [zero,Nat.cast_zero,sum_const_zero,zero_div]
      dsimp only [factor]
      positivity
    · have empty : (univ.filter fun bits => target<(output bits requests).card)=∅ := by
        have nonnegative : 0≤target := by dsimp only [target,factor]; positivity
        ext bits
        simp only [zero,Nat.cast_zero,not_lt.mpr nonnegative,filter_false,notMem_empty]
      rw [empty]
      simp only [finiteProbability,card_empty,Nat.cast_zero,zero_div]
      positivity

end OnlineReachabilityPreservers
