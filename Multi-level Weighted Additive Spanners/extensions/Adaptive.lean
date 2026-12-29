import SearchState
namespace MLWAS.FirstSet
open Finset Repair
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {S : Finset V}

/-- Probability of needing more than n vectors, under fresh uniform draws. -/
def survival : ℕ → State G S → ℝ :=
  Nat.rec (fun _ => 1) (fun _ prev s =>
    (∑ u : Ticket s, Sum.elim (fun _ => (0:ℝ)) prev (transition s u).val) /
      Fintype.card (Ticket s))

theorem zero (s : State G S) : survival 0 s = 1 := rfl

theorem succ (n : ℕ) (s : State G S) :
    survival (n+1) s = (∑ u : Ticket s, Sum.elim (fun _ => (0:ℝ)) (survival n)
      (transition s u).val) / Fintype.card (Ticket s) := rfl

theorem survival_nn (n : ℕ) (s : State G S) : 0 ≤ survival n s := by
  induction n generalizing s with
  | zero => simp [zero]
  | succ n ih =>
    rw [succ]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro u _
    cases (transition s u).val with
    | inl => exact le_rfl
    | inr t => exact ih t

theorem truncated (n : ℕ) (s : State G S) :
    ∑ i ∈ range n, survival i s ≤ 2*(remaining s:ℝ) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    let R := rejected G S s.w s.g
    have rare : R.card*2 ≤ Fintype.card (Ticket s) := by
      simp only [Ticket,Draw,Fintype.card_fun,Fintype.card_fin]
      exact retry_count (mass_pos s) (root V) S s.g
    have r : (R.card:ℝ)*2 ≤ Fintype.card (Ticket s) := by exact_mod_cast rare
    have hp : 0 < (Fintype.card (Ticket s):ℝ) := by
      have := mass_pos s
      simp only [Ticket,Draw,Fintype.card_fun,Fintype.card_fin]
      positivity
    have count : (∑ u : Ticket s, if u ∈ R then (2:ℝ) else 0) = R.card*2 := by
      rw [← sum_filter]
      simp
    rw [sum_range_succ']
    simp only [succ,zero]
    rw [← sum_div, sum_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
    apply le_trans (b := ∑ u : Ticket s, ((2*(remaining s:ℝ)-2) + (if u ∈ R then 2 else 0)))
    · apply sum_le_sum
      intro u _
      cases he : (transition s u).val with
      | inl a =>
        have z : (1:ℝ) ≤ remaining s := by exact_mod_cast positive s
        simp only [Sum.elim_inl,sum_const_zero]
        split <;> linarith
      | inr t =>
        simp only [Sum.elim_inr]
        apply (ih t).trans
        rcases (transition s u).property t he with h | ⟨eq,bad⟩
        · have z : (remaining t:ℝ)+1 ≤ remaining s := by exact_mod_cast h
          split <;> linarith
        · have m : u ∈ R := bad
          rw [eq,ite_eq_left m]
          linarith
    · rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,count]
      linarith only [r]

def job (G : Graph V) (S : Finset V) (n : ℕ) : ℝ :=
  if h : active G S ≠ ∅ then survival n (start h) else 0

theorem expected (G : Graph V) (S : Finset V) :
    Filter.Tendsto (job G S) Filter.atTop (nhds 0) ∧
    ∑' i, job G S i ≤ 2*(G.E.card:ℝ)*Repair.cap G G.E.card := by
  by_cases h : active G S ≠ ∅
  · have nn : ∀ i, 0 ≤ job G S i := by
      intro i
      simpa only [job,dite_eq_left h] using survival_nn i (start h)
    have bd : ∀ n, ∑ i ∈ range n, job G S i ≤ 2*(G.E.card:ℝ)*Repair.cap G G.E.card := by
      intro n
      simp only [job,dite_eq_left h]
      apply (truncated n (start h)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast initial h) (by norm_num)
    exact ⟨(summable_of_sum_range_le nn bd).tendsto_atTop_zero,
      Real.tsum_le_of_sum_range_le nn bd⟩
  simp only [show job G S = (fun _ => (0:ℝ)) by ext; simp [job,h]]
  simp
  positivity

theorem total (G : Graph V) (T : ℕ → Finset V) (L : ℕ) :
    (∑ k ∈ range (depth (Correction.height T L)), ∑' i, job G (T (first k)) i) ≤
    (depth (Correction.height T L):ℝ)*(2*G.E.card*Repair.cap G G.E.card) := by
  apply le_trans (sum_le_card_nsmul _ _ (2*(G.E.card:ℝ)*Repair.cap G G.E.card)
    (fun k _ => (expected G (T (first k))).2))
  simp
end
end MLWAS.FirstSet
