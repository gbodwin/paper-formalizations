import Rates515
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Rates515
variable {V : Type} [Fintype V] {γ R j i : ℕ} {a : ℝ}

def billAt (G : Graph V) (j w i : ℕ) (s : History V) : ℕ :=
  if i = 0 then 0 else charge G j w i s

/-- j=K−1. First sample A is independent of the chain starting with B. -/
theorem build (G : Graph V) (A : Finset V) (s : History V) (hj : 1 ≤ j)
    (D : Edges V) (stage : Walk13.Stage G (subgraph G D) (pool s 1) γ) (R : ℕ) :
    ∃ H : Edges V, D ⊆ H ∧ H.card ≤ D.card + (j+2)*Fintype.card V +
      ∑ i ∈ range (j+1), billAt G j (R+2*γ) i s ∧
      ∃ T : Walk13.System G (subgraph G H) (j+1) R γ,
        T.centers 1 = A ∧ ∀ i, 1 ≤ i → i ≤ j → T.centers (i+1) = pool s i := by
  let C (i : ℕ) : Set V := if i = 1 then A else if i ≤ j+1 then ↑(pool s (i-1)) else ∅
  have empty : C (j+1+1) = ∅ := by simp [C]
  have spec (i : ℕ) (h : 1 ≤ i) (g : i ≤ j) : C (i+1) = ↑(pool s i) := by
    simp [C,show i ≠ 0 by omega, g]
  choose f cf hf using fun i => forest G (C i)
  let w := R+2*γ
  have buy (i : ℕ) : ∃ P : Edges V, P.card ≤ billAt G j w i s ∧
      (1 ≤ i → i ≤ j → Join G (subgraph G P) (C (i+1)) (C (i+1+1)) (w^(i+1)) 0 0) := by
    by_cases h : 1 ≤ i ∧ i ≤ j
    · have h0 : i ≠ 0 := by omega
      rw [billAt,ite_eq_right h0,charge,spec i h.1 h.2]
      by_cases t : i = j
      · subst i
        obtain ⟨P,b,u⟩ := terminal G (pool s j) (w^(j+1))
        exact ⟨P,by simpa [Nat.mul_comm] using b,fun _ _ => empty.symm ▸ u⟩
      obtain ⟨P,b,u⟩ := join_exact G (C (i+1)) (C (i+1+1)) (w^(i+1))
      rw [spec i h.1 h.2,spec (i+1) (by omega) (by omega)] at b
      rw [spec i h.1 h.2] at u
      exact ⟨P,by simpa [t,Nat.mul_comm] using b,fun _ _ => u⟩
    exact ⟨∅,by simp,fun a b => (h ⟨a,b⟩).elim⟩
  choose p cp hp using buy
  let F := (range (j+2)).biUnion (fun i => f (i+1))
  let P := (range (j+1)).biUnion p
  let H := D ∪ F ∪ P
  have kd : D ⊆ H := subset_union_left.trans subset_union_left
  refine ⟨H,kd,?_,⟨C,fun _ _ e => e.1,?_,?_,?_,empty⟩,by simp [C],spec⟩
  · have bF : F.card ≤ (j+2)*Fintype.card V := by
      rw [← card_range (j+2)]
      apply Finset.card_biUnion_le_card_mul
      exact fun _ _ => cf _
    have bP : P.card ≤ ∑ i ∈ range (j+1), billAt G j w i s :=
      card_biUnion_le.trans (sum_le_sum fun i _ => cp i)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left bF _)) bP)
  · rw [show C 2 = ↑(pool s 1) from spec 1 le_rfl hj]
    exact stage.more kd
  · intro i hi hn
    apply (hf i).enlarge
    cases i with
    | zero => omega
    | succ i =>
      have inc : f (i+1) ⊆ F := subset_biUnion_of_mem (fun k => f (k+1))
        (mem_range.mpr (show i < j+2 by omega))
      exact inc.trans (subset_union_right.trans subset_union_left)
  · intro i hi hn
    cases i with
    | zero => omega
    | succ i =>
      have inc : p i ⊆ P := subset_biUnion_of_mem _ (mem_range.mpr (by omega))
      exact (hp i (by omega) (by omega)).enlarge (inc.trans subset_union_right)

theorem inflate (hr : 0 < R) (hi : i* (2*γ) ≤ R) :
    ((R+2*γ:ℕ):ℝ)^i ≤ Real.exp 1 * (R:ℝ)^i := by
  push_cast
  have r : (0:ℝ) < R := by positivity
  have v : (R:ℝ)+2*γ ≤ Real.exp (2*γ/R)*R := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*γ/R)) r.le
    rwa [add_mul,div_mul_cancel₀ _ r.ne',one_mul,add_comm] at this
  refine (pow_le_pow_left₀ (by positivity) v i).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc,div_le_iff₀ r,one_mul]
  exact_mod_cast hi

theorem meanCost (G : Graph V) (hn : 0 < Fintype.card V) (hr : 0 < R)
    (hR : (j+1)*(2*γ) ≤ R) (ha : 1 < a)
    (ht : target (Fintype.card V) γ R a (j+1) = 1) (hi : i ≤ j) :
    chain (prob (Fintype.card V) γ R a) j (fun s => (billAt G j (R+2*γ) i s:ℝ)) ≤
      Real.exp 1 * (Fintype.card V*a) := by
  by_cases z : i = 0
  · simp only [billAt,z,↓reduceIte,Nat.cast_zero,constant]
    have : 0 < a := by linarith
    positivity
  have l : 1 ≤ i := by omega
  let p := prob (Fintype.card V) γ R a
  have ok : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := fun t =>
    ⟨(legal hn hr ha γ t).1.le,(legal hn hr ha γ t).2⟩
  calc
    _ ≤ chain p j (fun s => Real.exp 1 * (charge G j R i s:ℝ)) := by
      apply Promote.compare p ok
      intro s
      simp only [billAt,ite_eq_right z,charge,Nat.cast_mul,Nat.cast_pow]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (inflate hr ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)).trans hR)) (by positivity)
    _ ≤ _ := by
      rw [homogeneous]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases hi.eq_or_lt with h|h
      · subst i;exact endBill G hn hr ha l ht
      exact per G hn hr ha γ l h
end Rates515
end
