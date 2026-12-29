import Calibration

noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Calibration
open GraphRegularity.Uniform
variable {V : Type} [Fintype V]

def emptyGraph (V : Type) : Graph V where
  edge := fun _ => 0
  node := fun _ => 1
  positive _ := zero_lt_one
  nonneg _ := le_rfl
  symm _ := rfl

def trivialResult (V : Type) : State V × Graph V := (start V,emptyGraph V)

theorem trivial_error (G : Graph V) :
    (∑ p, |(G.adj - (emptyGraph V).adj) p|) ≤ 2 * W G := by
  have h := (Calibrated.interval G.adj G.adj_nonneg).1
  have e : (∑ p, |(G.adj - (emptyGraph V).adj) p|) = total G.adj := by
    apply sum_congr rfl
    intro p _
    have hz : (emptyGraph V).adj p = 0 := by simp [Graph.adj,full,emptyGraph]
    rw [Pi.sub_apply,hz,sub_zero,abs_of_nonneg (G.adj_nonneg p)]
  rw [e,W]
  unfold Calibrated.m at h
  linarith only [h]

theorem small_case {η C K t : ℝ} {h : ℕ} (G : Graph V)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (ht : 2 ≤ t) (he : 0 ≤ η)
    (cal : C * W G ≤ Real.sqrt (max h 1 : ℕ) * η) (stop : ¬(0 < h ∧ 0 < η)) :
    (∑ p, |(G.adj - (emptyGraph V).adj) p|) ≤ K*(t*η) := by
  have w : W G ≤ η := by
    apply (le_mul_of_one_le_left (weight_nonneg G) hc).trans
    apply cal.trans
    by_cases hp : 0 < η
    · have h0 : h = 0 := Nat.eq_zero_of_not_pos (fun q => stop ⟨q,hp⟩)
      simp [h0]
    · have eq := le_antisymm (le_of_not_gt hp) he
      simp [eq]
  apply (trivial_error G).trans
  have hn : 0 ≤ t := by linarith only [ht]
  exact (mul_le_mul ht w (weight_nonneg G) hn).trans
    (le_mul_of_one_le_left (mul_nonneg hn he) hk)

theorem rect_bound (A : Mat V) (D : Cut V) : |rect A D| ≤ ∑ p, |A p| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  split <;> simp

def tolerance (G : Graph V) (a C ε : ℝ) := 4*a*ε*(C * W G)

variable {a C ε K : ℝ} {s : ℕ}

theorem prepare (G : Graph V) (he : 0 < ε) (ha : 1 ≤ a)
    (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * (s+1)) {h : ℕ}
    (hh : min s ⌊1 / ε^2⌋₊ + 1 ≤ 16 * max h 1) :
    0 ≤ tolerance G a C ε ∧
    C * W G ≤ Real.sqrt (max h 1 : ℕ) * tolerance G a C ε := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hw := weight_nonneg G
  unfold tolerance
  constructor
  · positivity
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hc' hw) (scaled he ha (cover ha hs hh))

variable [Nonempty V] (G : Graph V) (Q : Mat V → Cut V)

/-- Neither the greedy prefix nor the witnessing diagonal is an input to
the refinement. A nonpositive tolerance or zero steps gives one class. -/
def construct (strong : Bool) (η : ℝ) (h : ℕ) : State V × Graph V :=
  if ok : 0 < h ∧ 0 < η then run G Q strong ok.2 h ok.1 else trivialResult V

def scheduled (strong : Bool) (η : ℝ) (h : ℕ) : ℕ :=
  if 0 < h ∧ 0 < η then requests G Q strong η h else 0

theorem scheduled_bound (strong : Bool) (η : ℝ) (h : ℕ) :
    scheduled G Q strong η h ≤
      if strong then Fintype.card V ^ 3 else Fintype.card V := by
  unfold scheduled
  split
  · exact requests_bound _ _ _ _ _
  · exact Nat.zero_le _

/-- Weak part of Theorem 4 and Theorem 11. Any factor a ≥ 1 in the
inverse-square promise is allowed. The cap has no hidden exponent factor. -/
theorem weak (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * (s+1))
    (pr : ∃ d, Pseudo G.adj d s (C * W G))
    (hk : 1 ≤ K) (oracle : Oracle.Guarantee Q K) :
    let η := tolerance G a C ε
    let h := weakSteps ε s
    let Y := construct G Q false η h
    scheduled G Q false η h ≤ Fintype.card V ∧
    Fintype.card Y.1.J ≤ 2 ^ ⌊1 / ε^2⌋₊ ∧ ConstantOn Y.1.f Y.2 ∧
    ∀ D, |rect (G.adj - Y.2.adj) D| ≤ K * (17 * η) := by
  intro η h Y
  obtain ⟨hn,cal⟩ := prepare G he ha hc hs (h := h) (by unfold h weakSteps; omega)
  refine ⟨scheduled_bound G Q false η h,?_⟩
  unfold Y construct
  by_cases ok : 0 < h ∧ 0 < η
  · rw [dite_eq_left ok]
    have h1 : max h 1 = h := max_eq_left ok.1
    rw [h1] at cal
    obtain ⟨d,hd⟩ := pr
    have shrunk := pseudo_mono _ hd (show h ≤ s from min_le_left _ _)
    obtain ⟨bound,constant,err⟩ :=
      joint_weak G Q ok.2 ok.1 ⟨d,shrunk⟩ cal (zero_le_one.trans hk) oracle
    refine ⟨bound.trans ?_,constant,err⟩
    rw [show 4 = (2:ℕ)^2 by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold h weakSteps; omega)
  · rw [dite_eq_right ok]
    refine ⟨?_,fun _ _ _ _ => rfl,fun D => (rect_bound _ D).trans
      (small_case G hc hk (by norm_num) hn cal ok)⟩
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)

/-- Strong part of Theorem 4 and Theorem 12. The argument s measures
the height of the promised tower. Only its height enters the algorithm. -/
theorem strong (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * (s+1))
    (pr : ∃ d, Pseudo G.adj d (tw s) (C * W G))
    (hk : 1 ≤ K) (oracle : Oracle.Guarantee Q K) :
    let η := tolerance G a C ε
    let h := strongSteps ε s
    let Y := construct G Q true η h
    scheduled G Q true η h ≤ Fintype.card V ^ 3 ∧
    Fintype.card Y.1.J ≤ tw ⌊1 / ε^2⌋₊ ∧ ConstantOn Y.1.f Y.2 ∧
    ∀ D, Within Y.1.f D → tests (G.adj - Y.2.adj) D ≤ K * (11 * η) := by
  intro η h Y
  obtain ⟨hn,cal⟩ := prepare G he ha hc hs (h := h) (by unfold h strongSteps; omega)
  refine ⟨scheduled_bound G Q true η h,?_⟩
  unfold Y construct
  by_cases ok : 0 < h ∧ 0 < η
  · rw [dite_eq_left ok]
    have hp := ok.1
    have h1 : max h 1 = h := max_eq_left hp
    rw [h1] at cal
    obtain ⟨d,hd⟩ := pr
    have ht : 5*h+4 ≤ s := by unfold h strongSteps at hp ⊢; omega
    have shrunk := pseudo_mono _ hd (tw_mono.monotone ht)
    obtain ⟨bound,constant,err⟩ :=
      joint_strong G Q ok.2 ok.1 ⟨d,shrunk⟩ cal (zero_le_one.trans hk) oracle
    refine ⟨bound.trans (tw_mono.monotone ?_),constant,err⟩
    unfold h strongSteps
    omega
  · rw [dite_eq_right ok]
    refine ⟨?_,fun _ _ _ _ => rfl,fun D hD => (tests_le _ hD).trans
      (small_case G hc hk (by norm_num) hn cal ok)⟩
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact tw_mono.monotone (Nat.zero_le _)

end GraphRegularity.Calibration
