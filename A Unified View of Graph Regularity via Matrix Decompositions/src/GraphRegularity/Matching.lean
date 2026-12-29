import GraphRegularity.Light
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Matching

variable {V : Type} [Fintype V] [Nonempty V]

-- Ordered-pair version of D7. For a loopless symmetric graph this doubles the undirected sum.
def printed (A : Mat V) :=
  ∑ p, if A p = 0 then 0 else 1 / (coreD A p.1 * coreD A p.2)

def edges (e : V → V) : Mat V :=
  fun p => if e p.1 = p.2 then (Fintype.card V : ℝ) else 0

omit [Nonempty V] in
theorem regular (e : V → V) (i : V) : degree (edges e) i = Fintype.card V := by
  simp [degree,edges]

omit [Nonempty V] in
theorem total_edges (e : V → V) : total (edges e) = (Fintype.card V : ℝ)^2 := by
  rw [← mass_degree,mass]
  simp [regular,sq]

theorem strength (e : V → V) : printed (edges e) ≤ 1 := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd (v : V) : coreD (edges e) v = 2 * (Fintype.card V:ℝ) := by
    rw [coreD,regular,meanDegree,total_edges,sq,mul_div_cancel_right₀ _ hn.ne',two_mul]
  have he (p : V × V) :
      (if edges e p = 0 then 0 else 1 / (coreD (edges e) p.1 * coreD (edges e) p.2)) =
      if e p.1 = p.2 then 1 / (2 * (Fintype.card V:ℝ))^2 else 0 := by
    rw [hd,hd]
    by_cases h : e p.1 = p.2 <;> simp [edges,h,hn.ne',sq]
  unfold printed
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul]
  have hh : (1:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  nlinarith

omit [Nonempty V] in
theorem symmetric (e : V → V) (he : Function.Involutive e) (p : V × V) :
    edges e p.swap = edges e p := by
  have hh : e p.2 = p.1 ↔ e p.1 = p.2 := by
    constructor
    · intro h
      rw [← h,he p.2]
    · intro h
      rw [← h,he p.1]
  simp [edges,hh]

omit [Nonempty V] in
theorem exact_norm (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) {B : ℝ}
    (h : Pseudo A d (Fintype.card V ^ 2) B) :
    mass d * ‖input A d‖ ≤ B := by
  let r := Fintype.card V ^ 2
  have he : input A d = approx (input A d) (atom d) r := by
    apply sub_eq_zero.mp
    apply PiLp.ext
    intro p
    have hh := residual_entry A hd r p
    rw [show full d (output A d r) = A from decomposition_exact A hd,sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (root_pos hd p).ne'
  rw [he]
  exact h.2

theorem forced (e : V → V) (he : Function.Involutive e) {d : V → ℝ} {C : ℝ}
    (h : Pseudo (edges e) d (Fintype.card V ^ 2) (C * total (edges e))) :
    Real.sqrt (Fintype.card V) ≤ 8 * C := by
  let N : ℝ := Fintype.card V
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ mass d := mass_nn h.1
  have hg (p) : 0 ≤ edges e p := by unfold edges; split <;> positivity
  let mask := (Words.light d,Words.light d)
  have hl := Words.light_mass (edges e) h.1 (symmetric e he) hg N hn (regular e)
  let z : Vec (V × V) := WithLp.toLp 2 fun p =>
    if inside mask p ∧ e p.1 = p.2 then root d p else 0
  have hz : N * ‖z‖ ≤ 4 * mass d * Real.sqrt N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow (4 * mass d),Real.sq_sqrt hn.le,EuclideanSpace.real_norm_sq_eq,mul_sum]
    calc
      _ ≤ ∑ p : V × V, if e p.1 = p.2 then (4*mass d)^2 else 0 := by
        apply sum_le_sum
        intro p _
        simp only [z]
        split
        next hp =>
          rw [ite_eq_left hp.2,root_sq h.1]
          have hb := hp.1
          simp only [mask,inside,Bool.and_eq_true,Words.light,decide_eq_true_eq] at hb
          rw [sq (4*mass d)]
          apply le_trans _ (mul_le_mul hb.1 hb.2 (mul_pos hn (h.1 _)).le (by positivity))
          exact le_of_eq (by unfold N; ring)
        next =>
          rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
          split <;> positivity
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [N,mul_comm]
  have hx : rect (edges e) mask = ⟪input (edges e) d,z⟫ := by
    rw [rect,PiLp.inner_apply]
    apply sum_congr rfl
    intro p _
    rw [Real.inner_apply]
    by_cases u : inside mask p <;> by_cases v : e p.1 = p.2 <;>
      simp [input,z,u,v,edges,(root_pos h.1 p).ne']
  have h1 := (hl.trans_eq hx).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have h2 := mul_le_mul_of_nonneg_left hz (norm_nonneg (input (edges e) d))
  have h3 := mul_le_mul_of_nonneg_right (exact_norm _ h.1 h) (Real.sqrt_nonneg N)
  have ht : 0 < total (edges e) := by rw [total_edges]; exact pow_pos hn 2
  have h4 := mul_le_mul_of_nonneg_left h1 hn.le
  change Real.sqrt N ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos ht (Real.sqrt_pos.mpr hn))
  rw [← mul_assoc, mul_right_comm, ← sq,Real.sq_sqrt hn.le]
  linarith only [h2,h3,h4]

theorem theorem14_counterexample (C : ℝ) :
    ∃ n : ℕ, let V := Fin n × Bool
      ∃ A : Mat V, (∀ p, 0 ≤ A p) ∧ (∀ p, A p.swap = A p) ∧ (∀ v, A (v,v) = 0) ∧
      printed A ≤ 1 ∧ ∀ d, ¬Pseudo A d (Fintype.card V ^ 2) (C * total A) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((8*C)^2)
  have hn' : 0 < n := by exact_mod_cast (sq_nonneg _).trans_lt hn
  have hv : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn'
  let e : Fin n × Bool → Fin n × Bool := fun p => (p.1,!p.2)
  have hi : Function.Involutive e := by intro p; simp [e]
  refine ⟨n,edges e,?_,symmetric e hi,?_,strength e,fun d h => ?_⟩
  · intro p
    unfold edges
    split <;> positivity
  · rintro ⟨i,b⟩
    cases b <;> simp [edges,e]
  · have hh := forced e hi h
    have hh' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    rw [Real.sq_sqrt (by positivity),Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh'
    push_cast at hh'
    nlinarith

end GraphRegularity.Matching
