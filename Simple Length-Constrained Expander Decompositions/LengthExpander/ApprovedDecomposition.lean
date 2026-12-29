import LengthExpander.NonzeroOutput
import LengthExpander.DegreeDecomposition

/-! Definition 2.13 and Theorems 5.1 and 1.2 with the exact approved
exception. All tests of whether an increase vanishes are on actual edges. -/
namespace LengthExpander
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

def ZeroException (G : SimpleGraph V) (U : Sym2 V → ℕ) (A : NodeWeight V) : Prop :=
  G.edgeSet = ∅ ∨ (weightSize A = 0 ∧ ∀ e ∈ G.edgeSet, 0 < U e)

theorem zeroException_iff (G : SimpleGraph V) (U : Sym2 V → ℕ) (A : NodeWeight V) :
    ZeroException G U A ↔ ¬ CanIncrease G U A := by
  constructor
  · rintro h ⟨e,he,hcase⟩
    rcases h with h | ⟨hz,hpos⟩
    · simp [h] at he
    · have := hpos e he
      omega
  · intro h
    by_cases he : G.edgeSet = ∅
    · exact Or.inl he
    obtain ⟨e,hem⟩ := Set.nonempty_iff_ne_empty.mpr he
    exact Or.inr ⟨Nat.eq_zero_of_not_pos (fun hp => h ⟨e,hem,Or.inl hp⟩),
      fun f hf => Nat.pos_of_ne_zero (fun hz => h ⟨f,hf,Or.inr hz⟩)⟩

/-- The cost and expansion requirements are unchanged. -/
def ApprovedDecomposition (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (w : EdgeLength V) (A : NodeWeight V) (h s φ κ : ℝ) (C : EdgeLength V) : Prop :=
  IsDecomposition G U w A h s φ κ C ∧ (NonzeroOnEdges G C ∨ ZeroException G U A)

theorem approved_zero_iff {G : SimpleGraph V} {U : Sym2 V → ℕ}
    {w C : EdgeLength V} {A : NodeWeight V} {h s φ κ : ℝ}
    (hc : ApprovedDecomposition G U w A h s φ κ C) :
    (∀ e ∈ G.edgeSet, C e = 0) ↔ ZeroException G U A := by
  constructor
  · intro hz
    rcases hc.2 with ⟨e,he,hpos⟩ | h
    · exact False.elim ((ne_of_gt hpos) (hz e he))
    · exact h
  · intro hexc e he
    apply le_antisymm _ (hc.1.1 e)
    exact le_of_not_gt fun hp => (zeroException_iff G U A).mp hexc
      (nonzero_necessary hc.1.1 hc.1.2.1 ⟨e,he,hp⟩)

/-- Theorem 5.1. Any coefficient strictly above eight suffices, also
when the budget is zero but a free edge must be increased. -/
theorem approved_decomposition (G : SimpleGraph V) (U : Sym2 V → ℕ)
    (A : NodeWeight V) (w : EdgeLength V) (h s φ b : ℝ)
    (hh : 0 ≤ h) (hs : 2 ≤ s) (hφ : 0 < φ) (hb : 8 < b) :
    ∃ C, ApprovedDecomposition G U w A h s φ
      (b*(evenThreshold s:ℝ)*(2*(weightSize A:ℝ))^(2/(evenThreshold s:ℝ))) C := by
  let t : ℝ := evenThreshold s
  let x : ℝ := (2*(weightSize A:ℝ))^(2/t)
  have ht : 0 < t := by
    have h2 := (evenThreshold_bounds hs).1
    unfold t
    exact_mod_cast (show 0 < evenThreshold s by omega)
  by_cases can : CanIncrease G U A
  · by_cases hn : 0 < weightSize A
    · have hδ : 0 < (b-8)*t*x := by
        have : 0 < b-8 := sub_pos.mpr hb
        unfold x
        positivity
      obtain ⟨C,hne,hc⟩ := (rounded_nonzero_iff G U A w h s φ _ hh hs hφ hδ).mpr can
      refine ⟨C,?_,Or.inl hne⟩
      change IsDecomposition G U w A h s φ (8*t*x+(b-8)*t*x) C at hc
      rw [show 8*t*x+(b-8)*t*x = b*t*x by ring] at hc
      exact hc
    · obtain ⟨C,hne,hc,hcost,hexp⟩ :=
        (rounded_nonzero_iff G U A w h s φ 1 hh hs hφ one_pos).mpr can
      refine ⟨C,⟨hc,?_,hexp⟩,Or.inl hne⟩
      simpa [Nat.eq_zero_of_not_pos hn] using hcost
  · obtain ⟨C,hc,hcost,hexp⟩ := rounded_decomposition G U A w h s φ hh hs hφ.le
    refine ⟨C,⟨hc,hcost.trans ?_,hexp⟩,Or.inr ((zeroException_iff G U A).mpr can)⟩
    gcongr

/-- Theorem 1.2 in the normalization φm. The degree budgets use the
original graph. A nonempty edge set forces a nonzero cut. -/
theorem approved_degree_decomposition (G : SimpleGraph V) (w : EdgeLength V)
    (h s φ : ℝ) (hh : 0 ≤ h) (hs : 2 ≤ s) (hφ : 0 < φ) :
    ∃ C : EdgeLength V, (∀ e, 0 ≤ C e) ∧ (NonzeroOnEdges G C ∨ G.edgeSet = ∅) ∧
      cutCost G (fun _ => 1) C ≤
        (36*(evenThreshold s:ℝ)*(Fintype.card V:ℝ)^(4/(evenThreshold s:ℝ))) *
          φ * (Fintype.card G.edgeSet:ℝ) ∧
      IsExpander G (fun _ => 1) (applyCut w C (h*s)) (fun v => G.degree v) h s φ := by
  classical
  obtain ⟨C,⟨hc,hcost,hexp⟩,hne⟩ := approved_decomposition G (fun _ => 1)
    (fun v => G.degree v) w h s φ 9 hh hs hφ (by norm_num)
  have hdeg : weightSize (fun v => G.degree v) = 2*G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  refine ⟨C,hc,?_,?_,hexp⟩
  · rcases hne with hn | he | ⟨hz,_⟩
    · exact Or.inl hn
    · exact Or.inr he
    · right
      rw [hdeg] at hz
      have hemp : G.edgeFinset = ∅ := card_eq_zero.mp (by omega)
      ext e
      simp [← mem_edgeFinset,hemp]
  · let t : ℝ := evenThreshold s
    have ht : 2 ≤ t := by unfold t; exact_mod_cast (evenThreshold_bounds hs).1
    have htpos : 0 < t := by linarith
    have hn : (weightSize (fun v => G.degree v):ℝ) ≤ (Fintype.card V:ℝ)^2 := by
      have hsum : ∑ v, G.degree v ≤ ∑ _ : V, Fintype.card V :=
        sum_le_sum (fun v _ => (G.degree_lt_card_verts v).le)
      simp only [sum_const,card_univ,smul_eq_mul,← pow_two] at hsum
      unfold weightSize
      exact_mod_cast hsum
    have hpow : (2*(weightSize (fun v => G.degree v):ℝ))^(2/t) ≤
        2*(Fintype.card V:ℝ)^(4/t) := by
      have htwo : (2:ℝ)^(2/t) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1:ℝ) ≤ 2) ((div_le_one htpos).mpr ht)
      have heq : ((Fintype.card V:ℝ)^2)^(2/t) = (Fintype.card V:ℝ)^(4/t) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        norm_num
        ring
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),← heq]
      exact mul_le_mul htwo (Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity))
        (by positivity) (by norm_num)
    have hedge : G.edgeFinset.card = Fintype.card G.edgeSet := by simp [edgeFinset,Set.toFinset_card]
    apply hcost.trans
    calc
      _ ≤ 9*t*(2*(Fintype.card V:ℝ)^(4/t))*φ*(weightSize (fun v => G.degree v):ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hφ.le) (Nat.cast_nonneg _)
      _ = _ := by rw [hdeg,hedge]; unfold t; push_cast; ring

end LengthExpander
