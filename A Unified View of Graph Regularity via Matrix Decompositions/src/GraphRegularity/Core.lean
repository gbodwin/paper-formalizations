import GraphRegularity.Graphs
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity
variable {V : Type} [Fintype V]

def total (A : Mat V) := ∑ p, A p
def degree (A : Mat V) (v : V) := ∑ w, A (v,w)
def meanDegree (A : Mat V) := total A / Fintype.card V
def coreD (A : Mat V) (v : V) := degree A v + meanDegree A

def core (A : Mat V) :=
  ∑ p, A p ^ 2 / (coreD A p.1 * coreD A p.2)

theorem mass_degree (A : Mat V) : mass (degree A) = total A := by
  rw [total,Fintype.sum_prod_type]; rfl

theorem frobenius (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    ‖input A d‖ ^ 2 = ∑ p, A p ^ 2 / (d p.1 * d p.2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro p _
  change (A p / root d p) ^ 2 = _
  rw [div_pow,root_sq hd]

theorem core_unit (A : Mat V) (hA : ∀ p, A p = 0 ∨ A p = 1) :
    core A = ∑ p, A p / (coreD A p.1 * coreD A p.2) := by
  apply sum_congr rfl
  intro p _
  rcases hA p with h|h <;> simp [h]

theorem theorem14 (A : Mat V) (hn : ∀ p, 0 ≤ A p) (ht : 0 < total A) (r : ℕ) :
    Pseudo A (coreD A) r (2 * total A * Real.sqrt (core A)) := by
  have hv : Nonempty V := by
    by_contra he
    have : IsEmpty V := not_nonempty_iff.mp he
    simp [total] at ht
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd (i : V) : 0 < coreD A i :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => hn _) (div_pos ht hc)
  have hm : mass (coreD A) = 2 * total A := by
    unfold mass coreD
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,meanDegree,
      mul_div_cancel₀ _ hc.ne',two_mul]
    exact congrArg (· + total A) (mass_degree A)
  apply pseudo_of_frobenius A hd
  have h : ‖input A (coreD A)‖ ^ 2 = core A := frobenius A hd
  rw [hm,← h,Real.sqrt_sq (norm_nonneg _)]

theorem zero_pseudo (A : Mat V) (hn : ∀ p, 0 ≤ A p) (ht : total A = 0) (r : ℕ) :
    Pseudo A (fun _ => 1) r 0 := by
  have he : ∀ p, A p = 0 := fun p =>
    (sum_eq_zero_iff_of_nonneg (fun q _ => hn q)).mp ht p (mem_univ _)
  apply pseudo_of_frobenius A (fun _ => zero_lt_one)
  have hz : input A (fun _ => 1) = 0 := by
    apply PiLp.ext
    intro p
    simp [input,he]
  simp [hz]

def rounds (ε : ℝ) := ⌈1 / ε ^ 2⌉₊

theorem rounds_pos {ε : ℝ} (hε : 0 < ε) : 0 < rounds ε :=
  Nat.ceil_pos.mpr (by positivity)

theorem accuracy {ε u B : ℝ} (hε : 0 < ε) (hu : 0 ≤ u)
    (h : u * Real.sqrt (rounds ε) ≤ B) : u ≤ ε * B := by
  have hh : 1 ≤ ε * Real.sqrt (rounds ε) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,one_pow,Real.sq_sqrt (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp (Nat.le_ceil _)
  calc
    u ≤ u * (ε * Real.sqrt (rounds ε)) := le_mul_of_one_le_right hu hh
    _ = ε * (u * Real.sqrt (rounds ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hε.le

theorem theorem1 (A : Mat V) (h : ∀ p, |A p| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i < rounds ε, ∃ (C : Fin i → Cut V) (c : Fin i → ℝ),
      ∀ S, |rect (A - fun p => ∑ k, if inside (C k) p then c k else 0) S| ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨i,hi,he⟩ := lemma10 A (rounds_pos hε) (dense A h _)
  obtain ⟨C,c,hc⟩ := cuts A (fun _ => zero_lt_one) i
  refine ⟨i,hi,C,c,fun S => ?_⟩
  have hh : full (fun _ => 1) (output A (fun _ => 1) i) =
      fun p => ∑ k, if inside (C k) p then c k else 0 := by
    funext p
    simp [full,hc]
  rw [← hh]
  exact accuracy hε (abs_nonneg _) (he S)

theorem theorem4_weak (G : Graph V) {d : V → ℝ} {ε B : ℝ} (hε : 0 < ε)
    (h : Pseudo G.adj d (rounds ε) B) :
    ∃ i < rounds ε, ∃ (f : V → Label i) (H : Graph V), H.node = d ∧ ConstantOn f H ∧
    ∀ C, |rect (G.adj - H.adj) C| ≤ ε * (2 * B) := by
  obtain ⟨i,hi,f,H,hd,hf,he⟩ := weak_graph G (rounds_pos hε) h
  exact ⟨i,hi,f,H,hd,hf,fun C => accuracy hε (abs_nonneg _) (he C)⟩

theorem theorem4_strong (G : Graph V) {d : V → ℝ} {ε B : ℝ} (hε : 0 < ε)
    (h : Pseudo G.adj d (tower (rounds ε) (rounds ε)) B) :
    ∃ i ≤ tower (rounds ε) (rounds ε), ∃ (f : V → Label i) (H : Graph V),
    H.node = d ∧ ConstantOn f H ∧
    ∀ C, Within f C → tests (G.adj - H.adj) C ≤ ε * (4 * B) := by
  obtain ⟨i,hi,f,H,hd,hf,he⟩ := strong_graph G (rounds_pos hε) h
  exact ⟨i,hi,f,H,hd,hf,fun C hC => accuracy hε (sum_nonneg fun _ _ => abs_nonneg _) (he C hC)⟩

end GraphRegularity
