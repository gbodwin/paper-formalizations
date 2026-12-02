import OnlineReachabilityPreservers.SteinerSamplingWork
import OnlineReachabilityPreservers.SteinerThinRound

/-! Thin rounding can draw its thresholds from a fixed polynomial number of fair bits. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V : Type*} [LinearOrder V]

/-- The number of bits read per arc. -/
def thinModuloWidth (arcs : ℕ) : ℕ := 2*uniformProposalWidth arcs

theorem thinModuloWidth_supply {m : ℕ} (hm : 0<m) : m^2≤2^thinModuloWidth m ∧ 2^thinModuloWidth m≤4*m^2 := by
  have range := uniformProposalSize_bounds hm
  rw [thinModuloWidth,Nat.mul_comm 2,pow_mul]
  exact ⟨Nat.pow_le_pow_left range.1 2,(Nat.pow_le_pow_left range.2 2).trans_eq (by ring)⟩

theorem thinModuloBudget_polynomial (m : ℕ) : m*thinModuloWidth m≤2*m^2 := by
  calc
    _ = (2*m)*uniformProposalWidth m := by unfold thinModuloWidth; ac_rfl
    _ ≤ (2*m)*m := Nat.mul_le_mul_left _ (uniformProposalWidth_le m)
    _ = _ := by ring

/-- Reduce each independently drawn bit rank modulo the number of arcs. -/
def thinModuloThresholds (G : Arcs V) {P : ℕ} (raw : G → Fin P) : ThinSample G :=
  fun e => ⟨(raw e).val % G.card,Nat.mod_lt _ (card_pos.mpr ⟨e.val,e.property⟩)⟩

/-- The fixed array gives each arc one block of fair bits. -/
def thinThresholdsFromFairBits (G : Arcs V) (bits : G → Fin (thinModuloWidth G.card) → Bool) : ThinSample G :=
  thinModuloThresholds G (fun e => uniformBitsEquiv _ (bits e))

private theorem remainderFiber_card_le (m P : ℕ) (r : Fin m) :
    ((univ : Finset (Fin P)).filter fun a => a.val%m=r.val).card ≤ P/m+1 := by
  classical
  let U := (univ : Finset (Fin P)).filter fun a => a.val%m=r.val
  let quotient (a : U) : Fin (P/m+1) :=
    ⟨a.val.val/m,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt a.val.isLt))⟩
  have injective : Function.Injective quotient := by
    intro a b same
    apply Subtype.ext
    apply Fin.ext
    have q : a.val.val/m=b.val.val/m := congrArg Fin.val same
    have aRem := (mem_filter.mp a.property).2
    have bRem := (mem_filter.mp b.property).2
    calc
      _ = a.val.val%m+m*(a.val.val/m) := (Nat.mod_add_div _ _).symm
      _ = b.val.val%m+m*(b.val.val/m) := by rw [q,aRem,bRem]
      _ = _ := Nat.mod_add_div _ _
  simpa only [Fintype.card_coe,Fintype.card_fin,U] using Fintype.card_le_of_injective quotient injective

private theorem remainderFiber_probability (m P : ℕ) (r : Fin m) (hm : 0<m) (many : m^2≤P) :
    finiteProbability ((univ : Finset (Fin P)).filter fun a => a.val%m=r.val) ≤
      (1+1/(m:ℝ))/(m:ℝ) := by
  let U := (univ : Finset (Fin P)).filter fun a => a.val%m=r.val
  have m0 : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have p0 : (0:ℝ)<P := Nat.cast_pos.mpr ((Nat.pow_pos hm).trans_le many)
  have big : (m:ℝ)^2≤P := by exact_mod_cast many
  have q : ((P/m:ℕ):ℝ)≤(P:ℝ)/m := by
    apply (le_div_iff₀ m0).mpr
    exact_mod_cast Nat.div_mul_le_self P m
  unfold finiteProbability
  rw [Fintype.card_fin]
  change (U.card:ℝ)/(P:ℝ)≤_
  calc
    _ ≤ (((P/m:ℕ):ℝ)+1)/(P:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast remainderFiber_card_le m P r) p0.le
    _ ≤ ((P:ℝ)/(m:ℝ)+1)/(P:ℝ) := div_le_div_of_nonneg_right (add_le_add q le_rfl) p0.le
    _ = 1/(m:ℝ)+1/(P:ℝ) := by field_simp
    _ ≤ 1/(m:ℝ)+1/(m:ℝ)^2 := add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) big)
    _ = _ := by ring

private noncomputable def thinModuloFiber (G : Arcs V) (P : ℕ) (sample : ThinSample G) : Finset (G → Fin P) := by
  classical
  exact univ.filter fun raw => thinModuloThresholds G raw=sample

private theorem thinModuloFiber_probability (G : Arcs V) (P : ℕ) (sample : ThinSample G)
    (hm : 0<G.card) (many : G.card^2≤P) :
    finiteProbability (thinModuloFiber G P sample)≤Real.exp 1/(G.card:ℝ)^G.card := by
  classical
  let m := G.card
  let allowed (e : G) := (univ : Finset (Fin P)).filter fun a => a.val%m=(sample e).val
  have event : thinModuloFiber G P sample=constrainedSamples allowed := by
    ext raw
    simp only [thinModuloFiber,constrainedSamples,mem_filter,mem_univ,true_and,allowed]
    constructor
    · intro same e
      exact congrArg Fin.val (congrFun same e)
    · intro each
      funext e
      exact Fin.ext (each e)
  rw [event,finiteProbability_constrainedSamples]
  have m0 : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have growth : (1+1/(m:ℝ))^m≤Real.exp 1 := by
    calc
      _ ≤ (Real.exp (1/(m:ℝ)))^m := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp (1/(m:ℝ))) m
      _ = _ := by rw [← Real.exp_nat_mul,mul_one_div,div_self m0.ne']
  calc
    _ ≤ ∏ _e : G, (1+1/(m:ℝ))/(m:ℝ) := prod_le_prod₀
      (fun e _ => finiteProbability_nonneg _) (fun e _ => remainderFiber_probability m P (sample e) hm many)
    _ = ((1+1/(m:ℝ))/(m:ℝ))^m := by rw [prod_const,card_univ,Fintype.card_coe]
    _ = ((1+1/(m:ℝ))^m)/(m:ℝ)^m := div_pow ..
    _ ≤ _ := div_le_div_of_nonneg_right growth (by positivity)

private theorem thinModuloMean_transfer (G : Arcs V) (P : ℕ) (cost : ThinSample G → ℝ)
    (nonnegative : ∀ s, 0≤cost s) (hm : 0<G.card) (many : G.card^2≤P) :
    (∑ raw : G → Fin P, cost (thinModuloThresholds G raw))/(P:ℝ)^G.card ≤
      Real.exp 1*((∑ s : ThinSample G, cost s)/(G.card:ℝ)^G.card) := by
  classical
  let rawCost (raw : G → Fin P) := cost (thinModuloThresholds G raw)
  have totals : (∑ raw : G → Fin P, rawCost raw)=
      ∑ s : ThinSample G, (thinModuloFiber G P s).card*cost s := by
    symm
    calc
      _ = ∑ s : ThinSample G, ∑ raw ∈ thinModuloFiber G P s, rawCost raw := by
        apply sum_congr rfl
        intro s _
        have constant (raw : G → Fin P) (present : raw∈thinModuloFiber G P s) :
            rawCost raw=cost s := congrArg cost (mem_filter.mp present).2
        rw [sum_congr rfl constant]
        simp [nsmul_eq_mul]
      _ = _ := by
        simpa [thinModuloFiber] using sum_fiberwise_eq_sum_filter univ univ (thinModuloThresholds G) rawCost
  have volume : (Fintype.card (G → Fin P):ℝ)=(P:ℝ)^G.card := by
    simp [Fintype.card_pi]
  change (∑ raw : G → Fin P, rawCost raw)/(P:ℝ)^G.card≤_
  calc
    _ = ∑ s : ThinSample G, finiteProbability (thinModuloFiber G P s)*cost s := by
      rw [totals,sum_div]
      apply sum_congr rfl
      intro s _
      rw [finiteProbability,volume,mul_div_right_comm]
    _ ≤ ∑ s : ThinSample G, (Real.exp 1/(G.card:ℝ)^G.card)*cost s := by
      apply sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_right (thinModuloFiber_probability G P s hm many) (nonnegative s)
    _ = _ := by rw [← mul_sum]; ring

/-- The finite fair-bit law increases the mean of any nonnegative cost by
at most e compared with uniform product thresholds. -/
theorem thinFairBitMean_le (G : Arcs V) (cost : ThinSample G → ℝ)
    (nonnegative : ∀ s, 0≤cost s) (hm : 0<G.card) :
    (∑ bits : G → Fin (thinModuloWidth G.card) → Bool, cost (thinThresholdsFromFairBits G bits))/
        (Fintype.card (G → Fin (thinModuloWidth G.card) → Bool):ℝ) ≤
      Real.exp 1*((∑ s : ThinSample G, cost s)/(G.card:ℝ)^G.card) := by
  classical
  let P := 2^thinModuloWidth G.card
  let recode : (G → Fin (thinModuloWidth G.card) → Bool) ≃ (G → Fin P) :=
    Equiv.piCongrRight (fun _ => uniformBitsEquiv _)
  have volume : (Fintype.card (G → Fin (thinModuloWidth G.card) → Bool):ℝ)=(P:ℝ)^G.card := by
    rw [Fintype.card_congr recode]
    simp [Fintype.card_pi]
  have totals : (∑ bits : G → Fin (thinModuloWidth G.card) → Bool, cost (thinThresholdsFromFairBits G bits)) =
      ∑ raw : G → Fin P, cost (thinModuloThresholds G raw) :=
    Fintype.sum_equiv recode _ _ (fun _ => rfl)
  rw [totals,volume]
  exact thinModuloMean_transfer G P cost nonnegative hm (thinModuloWidth_supply hm).1

/-- The set of fixed bit arrays whose threshold vector belongs to an event. -/
noncomputable def thinFairBitPreimage (G : Arcs V) (event : Finset (ThinSample G)) :
    Finset (G → Fin (thinModuloWidth G.card) → Bool) := by
  classical
  exact univ.filter fun bits => thinThresholdsFromFairBits G bits∈event

/-- An event under the bit sampler has at most e times its probability
under independent uniform threshold coordinates. -/
theorem thinFairBitProbability_le (G : Arcs V) (event : Finset (ThinSample G)) (hm : 0<G.card) :
    finiteProbability (thinFairBitPreimage G event)≤Real.exp 1*thinProbability G event := by
  classical
  let indicator (sample : ThinSample G) : ℝ := if sample∈event then 1 else 0
  have positive (s : ThinSample G) : 0 ≤ indicator s := by
    dsimp only [indicator]
    split <;> positivity
  have bitsCount :
      (∑ bits : G → Fin (thinModuloWidth G.card) → Bool, indicator (thinThresholdsFromFairBits G bits)) =
        ((thinFairBitPreimage G event).card:ℝ) := by
    dsimp only [indicator,thinFairBitPreimage]
    rw [← sum_filter]
    simp [nsmul_eq_mul]
  have uniformCount : (∑ s : ThinSample G, indicator s)=(event.card:ℝ) := by
    dsimp only [indicator]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [nsmul_eq_mul]
  have bound := thinFairBitMean_le G indicator positive hm
  rw [bitsCount,uniformCount] at bound
  exact bound

end OnlineReachabilityPreservers
