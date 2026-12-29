import Better.SpannerTheorems
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Better.Balls

universe u

/-- Exact real-parameter reading of the advertised tradeoff. -/
def RealGuarantee (ε C : ℝ) (regime : ℕ → ℝ → Prop) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
    1 ≤ E → E ≤ (Fintype.card V : ℝ) ^ (1/3 : ℝ) → regime (Fintype.card V) E →
    ∃ (H : SimpleGraph V) (d : ℕ), H ≤ G ∧
      (∀ x y, H.edist x y ≤ G.edist x y + d) ∧
      (H.edgeSet.ncard : ℝ) ≤ C*Fintype.card V*E ∧
      (d : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (3/7+ε) / E ^ (9/7 : ℝ)

theorem epsilon_index {ε : ℝ} (pos : 0 < ε) : ∃ a : ℕ, 0 < a ∧ 1 ≤ ε*a := by
  obtain ⟨k,h⟩ := exists_nat_one_div_lt pos
  refine ⟨k+1,by omega,?_⟩
  push_cast
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < k+1)).mp h).le

theorem real_error {ε E : ℝ} {a n d C : ℕ} (ha : 0 < a) (slack : 1 ≤ ε*a)
    (hc : 0 < C) (hn : 0 < n) (he : 1 ≤ E)
    (rate : (d^7*⌊E⌋₊^9)^a ≤ C*n^(3*a+1)) :
    (d : ℝ) ≤ (2^9*C : ℝ) * (n : ℝ)^(3/7+ε) / E^(9/7 : ℝ) := by
  have ep : 0 < E := by linarith
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cp : (1:ℝ) ≤ C := by exact_mod_cast hc
  have fl : E ≤ 2*(⌊E⌋₊ : ℝ) := by
    have f1 : (1:ℝ) ≤ ⌊E⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff E).mpr he
    linarith [Nat.lt_floor_add_one E]
  have ctr : (C : ℝ) ≤ (C : ℝ)^(7*a) := by
    exact le_self_pow₀ cp (by omega)
  have exp : (n : ℝ)^(3*a+1) ≤ (n : ℝ)^((3/7+ε)*((7*a:ℕ):ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le np
    push_cast
    linarith
  have ineq : ((d : ℝ)^7 * (⌊E⌋₊:ℝ)^9)^a ≤ C*(n : ℝ)^(3*a+1) := by exact_mod_cast rate
  have ctrl : ((2:ℝ)^9)^a ≤ ((2:ℝ)^9)^(7*a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  apply (le_div_iff₀ (by positivity : 0 < E^(9/7 : ℝ))).mpr
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : 7*a ≠ 0)).mp
  calc
    _ = ((d : ℝ)^7 * E^9)^a := by
      rw [pow_mul,mul_pow,← Real.rpow_mul_natCast ep.le]
      norm_num
    _ ≤ ((d : ℝ)^7 * (2*⌊E⌋₊ : ℝ)^9)^a :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ep.le fl _) (by positivity)) _
    _ = ((2:ℝ)^9)^a*((d : ℝ)^7*(⌊E⌋₊:ℝ)^9)^a := by rw [← mul_pow]; ring
    _ ≤ ((2:ℝ)^9)^(7*a)*(C*(n : ℝ)^(3*a+1)) :=
      mul_le_mul ctrl ineq (by positivity) (by positivity)
    _ ≤ ((2:ℝ)^9)^(7*a)*((C:ℝ)^(7*a)*(n : ℝ)^((3/7+ε)*((7*a:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ctr exp (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [Real.rpow_mul_natCast (by positivity),← mul_assoc,← mul_pow,← mul_pow]

theorem real_transfer {ε : ℝ} {a C : ℕ} (ha : 0 < a) (slack : 1 ≤ ε*a)
    (hc : 0 < C) {R : ℕ → ℕ → Prop} {S : ℕ → ℝ → Prop} (g : Guarantee.{u} a C R)
    (reg : ∀ n E, 1 ≤ E → S n E → R n ⌊E⌋₊) :
    RealGuarantee.{u} ε (2^9*C) S := by
  intro V inst G E low high h
  have ep : 0 < E := by linarith
  have fl := Nat.floor_le ep.le
  have pos := (Nat.one_le_floor_iff E).mpr low
  have range : ⌊E⌋₊^3 ≤ Fintype.card V := by
    have m := pow_le_pow_left₀ (by positivity) (fl.trans high) 3
    rw [← Real.rpow_mul_natCast (by positivity)] at m
    norm_num at m
    exact_mod_cast m
  obtain ⟨H,d,le,span,size,rate⟩ := g G ⌊E⌋₊ pos range (reg _ E low h)
  have hn := (pow_pos (show 0 < ⌊E⌋₊ from pos) 3).trans_le range
  refine ⟨H,d,le,span,?_,real_error ha slack hc hn low rate⟩
  have sz : (H.edgeSet.ncard : ℝ) ≤ (C:ℝ)*Fintype.card V*(⌊E⌋₊:ℝ) := by exact_mod_cast size
  apply sz.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (C:ℝ) ≤ 2^9*C)
    (by positivity)) fl (by positivity) (by positivity)
end Better.Balls

namespace Better.Balls
universe u
variable {ε : ℝ}

/-- The conditional result for the entire real density interval. -/
theorem theorem_four {K : ℕ} (c : Conjecture.{u} K) (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C (fun _ _ => True) := by
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  obtain ⟨C,hc,g⟩ := theorem_twelve c ha
  exact ⟨2^9*C,by positivity,real_transfer.{u} (R := fun _ _ => True) (S := fun _ _ => True) ha sl hc g (by intros; trivial)⟩

theorem real_low (pos : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C (fun _ E => E ≤ L) := by
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  obtain ⟨C,hc,g⟩ := theorem_four_low.{u} ha ⌊L⌋₊
  exact ⟨2^9*C,by positivity,real_transfer.{u} (R := fun _ E => E ≤ ⌊L⌋₊) (S := fun _ E => E ≤ L) ha sl hc g (fun _ _ _ h => Nat.floor_mono h)⟩

/-- Any fixed positive implicit lower-bound constant is allowed. -/
theorem real_high (pos : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C
      (fun n E => c*(n : ℝ)^(2/13 : ℝ) ≤ E) := by
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  let L := ⌈(2/c)^13⌉₊
  obtain ⟨C,hC,g⟩ := theorem_four_high.{u} ha L
  refine ⟨2^9*C,by positivity,real_transfer.{u} (R := fun n E => n^2 ≤ L*E^13) (S := fun n E => c*(n : ℝ)^(2/13 : ℝ) ≤ E) ha sl hC g ?_⟩
  intro n E low hi
  have f1 : (1:ℝ) ≤ ⌊E⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff E).mpr low
  have le : (n : ℝ)^(2/13 : ℝ) ≤ (2/c)*(⌊E⌋₊:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [Nat.lt_floor_add_one E]
  have h := pow_le_pow_left₀ (by positivity) le 13
  rw [← Real.rpow_mul_natCast (by positivity),mul_pow] at h
  norm_num at h
  have hl : (2/c)^13 ≤ (L:ℝ) := Nat.le_ceil _
  have b := h.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  exact_mod_cast b

theorem linear_real (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      ∃ (H : SimpleGraph V) (d : ℕ), H ≤ G ∧
        (∀ x y, H.edist x y ≤ G.edist x y + d) ∧
        (H.edgeSet.ncard : ℝ) ≤ C*Fintype.card V ∧
        (d : ℝ) ≤ C*(Fintype.card V : ℝ)^(3/7+ε) := by
  obtain ⟨C,hc,g⟩ := real_low.{u} pos 1
  refine ⟨C,hc,?_⟩
  intro V inst G
  by_cases h : 0 < Fintype.card V
  · have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast h
    have high : (1:ℝ) ≤ (Fintype.card V : ℝ)^(1/3:ℝ) := Real.one_le_rpow hn (by norm_num)
    simpa using g G 1 le_rfl high le_rfl
  have z : Fintype.card V = 0 := by omega
  have sz := edge_limit G
  rw [z] at sz
  have zero : G.edgeSet.ncard = 0 := by norm_num at sz; exact sz
  exact ⟨G,0,le_rfl,by simp,by simp [zero,z],by simp only [Nat.cast_zero]; positivity⟩
end Better.Balls
