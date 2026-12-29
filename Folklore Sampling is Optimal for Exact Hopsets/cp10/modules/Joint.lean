import ProductLaw
import Tracks
namespace BH.Source
open Finset MeasureTheory
open Classical
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def Regular (F : Step) (L n q : ℕ) (I : Finset Label) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a.1 < b.1 → Small F L n q a b

theorem joint (F : Ω → Step) (L n q : ℕ) (hn : 3 ≤ n) (I : Finset Label)
    (size : I.card ≤ n^2)
    (bound : ∀ a ∈ I, ∀ b ∈ I, a.1 < b.1 →
        μ.real {w | ¬ Small (F w) L n q a b} ≤ 1/(n:ℝ)^8) :
    μ.real {w | ¬ Regular (F w) L n q I} ≤ 1/(n:ℝ)^4 := by
  let T := (I ×ˢ I).filter fun e => e.1.1 < e.2.1
  let bad := fun e : Label × Label => {w | ¬ Small (F w) L n q e.1 e.2}
  have size' : T.card ≤ n^4 := by
    apply (card_filter_le _ _).trans
    rw [card_product]
    exact (Nat.mul_le_mul size size).trans (by rw [← pow_add])
  have sub : {w | ¬ Regular (F w) L n q I} ⊆ ⋃ e ∈ T, bad e := by
    intro w hw
    change ¬ Regular (F w) L n q I at hw
    unfold Regular at hw
    push Not at hw
    obtain ⟨a,ha,b,hb,lt,u⟩ := hw
    exact Set.mem_iUnion₂.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,lt⟩,u⟩
  have bnd : ∀ e ∈ T, μ.real (bad e) ≤ 1/(n:ℝ)^8 := by
    rintro ⟨a,b⟩ h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact bound a (mem_product.mp h1).1 b (mem_product.mp h1).2 h2
  apply ((measureReal_mono sub (measure_ne_top μ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans
  apply (sum_le_sum bnd).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (n:ℝ)^8 = (n:ℝ)^4*n^4 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size') (by positivity)

theorem select_good (F : Ω → Step) (L n q : ℕ) (hn : 3 ≤ n) (I : Finset Label)
    (good : Set Ω) (mass : 1/2 ≤ μ.real good)
    (h : μ.real {w | ¬ Regular (F w) L n q I} ≤ 1/(n:ℝ)^4)
    (ord : ∀ w, Ordered (F w)) :
    ∃ w ∈ good, Regular (F w) L n q I ∧ Loads (F w) L n q I := by
  by_contra! fail
  have sub : good ⊆ {w | ¬ Regular (F w) L n q I} :=
    fun w hw reg => fail w hw reg (loads_of_small (ord w) _ _ _ I reg)
  have high : (2:ℝ) < (n:ℝ)^4 := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith [pow_le_pow_left₀ (by norm_num) hn' 4]
  have low := (mass.trans (measureReal_mono sub (measure_ne_top μ _))).trans h
  exact (not_lt_of_ge low) (by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)

omit [MeasurableSpace Ω] in
theorem small_tail {F : Ω → Step} {L n q : ℕ} {a b : Label} {w : Ω}
    (bad : ¬ Small (F w) L n q a b) :
    1 < (hits (fun i ω => diff (F ω) a b i) L w).card ∧
    8*q*Real.log n/((b.1:ℝ)-a.1) < ((hits (fun i ω => diff (F ω) a b i) L w).card:ℝ) := by
  have le := meet_hits F L a b w
  unfold Small at bad
  push Not at bad
  exact ⟨lt_of_lt_of_le bad.1 le,lt_of_lt_of_le bad.2 (Nat.cast_le.mpr le)⟩

end BH.Source
