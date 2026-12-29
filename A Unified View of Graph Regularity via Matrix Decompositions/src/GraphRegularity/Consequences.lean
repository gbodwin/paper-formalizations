import GraphRegularity.Partition

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]

theorem finish (x : Vec ι) (a : κ → Vec ι)
    (sep : ∀ z : Vec ι, (∀ k, ⟪z, a k⟫ = 0) → z = 0) :
    approx x a (Fintype.card ι) = x := by
  have heq : ∀ n, approx x a n = x ↔ x ∈ stage x a n :=
    fun _ => Submodule.starProjection_eq_self_iff
  have growth (n : ℕ) (hn : x ∉ stage x a n) : stage x a n < stage x a (n+1) := by
    refine lt_of_le_of_ne (nested x a (Nat.le_succ n)) (fun e => hn ?_)
    have h : approx x a (n+1) = approx x a n := 
      congrArg (fun U : Submodule ℝ (Vec ι) => U.starProjection x) e.symm
    apply (heq n).mp
    apply Eq.symm
    apply sub_eq_zero.mp
    apply sep
    intro k
    have hb := residual x a n k
    rw [phi,h,sub_self,norm_zero,zero_mul] at hb
    exact abs_nonpos_iff.mp hb
  have hdim : ∀ n, x ∉ stage x a n → n ≤ Module.finrank ℝ (stage x a n) := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have hh : x ∉ stage x a n := fun hm => hn (nested x a (Nat.le_succ _) hm)
      exact Nat.succ_le_of_lt ((ih hh).trans_lt (Submodule.finrank_lt_finrank_of_lt (growth n hh)))
  rw [heq]
  by_contra hn
  have hu := Submodule.finrank_lt_finrank_of_lt (growth _ hn)
  have ht := (stage x a (Fintype.card ι+1)).finrank_le
  rw [finrank_euclideanSpace] at ht
  exact (not_lt_of_ge ht) ((hdim _ hn).trans_lt hu)

variable {V : Type} [Fintype V]

theorem decomposition_exact (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v) :
    full d (output A d (Fintype.card V ^ 2)) = A := by
  have h := finish (input A d) (atom d) (by
    intro z hz
    apply PiLp.ext
    intro p
    let C : Cut V := (fun u => decide (u = p.1), fun v => decide (v = p.2))
    have ht := hz C
    rw [PiLp.inner_apply, Fintype.sum_eq_single p] at ht
    · simp [atom, inside, C] at ht
      exact ht.resolve_left (root_pos hd p).ne'
    · intro q hq
      have hn : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun hh => hq (Prod.ext hh.1 hh.2)
      simp [atom, inside, C, hn])
  rw [Fintype.card_prod, ← sq] at h
  funext p
  have he := residual_entry A hd (Fintype.card V ^ 2) p
  rw [h, sub_self, PiLp.zero_apply, zero_mul,Pi.sub_apply] at he
  exact (sub_eq_zero.mp he).symm

theorem pseudo_of_frobenius (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v)
    (r : ℕ) {B : ℝ} (h : mass d * ‖input A d‖ ≤ B) : Pseudo A d r B :=
  ⟨hd, le_trans (mul_le_mul_of_nonneg_left
    (Submodule.norm_starProjection_apply_le _ _) (mass_nn hd)) h⟩

theorem dense (A : Mat V) (h : ∀ p, |A p| ≤ 1) (r : ℕ) :
    Pseudo A (fun _ => 1) r (Fintype.card V ^ 2 : ℝ) := by
  apply pseudo_of_frobenius A (fun _ => zero_lt_one)
  have hn : ‖input A (fun _ => 1)‖ ≤ (Fintype.card V : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    apply le_trans (b := ∑ _ : V × V, (1:ℝ)^2)
    · apply sum_le_sum
      intro p _
      simpa [input, root] using (sq_le_sq.mpr (show |A p| ≤ |(1:ℝ)| by simpa using h p))
    · simp [Fintype.card_prod, sq]
  simpa [mass, sq] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (Fintype.card V))

abbrev Box {s : Type} (n : s → ℕ) := ∀ i, Fin (n i) → Bool
abbrev Index {s : Type} (n : s → ℕ) := ∀ i, Fin (n i)

variable {s : Type} [Fintype s] {n : s → ℕ}

def boxAtom (C : Box n) : Vec (Index n) :=
  WithLp.toLp 2 fun p => if ∀ i, C i (p i) then 1 else 0

theorem theorem18 (T : Vec (Index n)) (r : ℕ) (hr : 0 < r) :
    ∃ i < r, ∃ (C : Fin i → Box n) (c : Fin i → ℝ),
      ∀ b : Box n, |∑ p, if ∀ j, b j (p j) then
        T p - (∑ t, c t • boxAtom (C t)) p else 0| * Real.sqrt r ≤
          ‖T‖ * Real.sqrt (∏ j, (n j : ℝ)) := by
  obtain ⟨i,hi,he⟩ := small_step T boxAtom r hr
  obtain ⟨c,hc⟩ := expansion T boxAtom i
  refine ⟨i,hi,fun t => pick T boxAtom t.val,c,fun b => ?_⟩
  rw [hc]
  have hb : ‖boxAtom b‖ ≤ Real.sqrt (∏ j, (n j : ℝ)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (by positivity)]
    apply le_trans (b := ∑ _ : Index n, (1:ℝ))
    · apply sum_le_sum
      intro p _
      simp only [boxAtom, WithLp.ofLp_toLp]
      split <;> simp
    · simp [Index,Fintype.card_pi]
  have ht : (∑ p : Index n, if ∀ j, b j (p j) then
        T p - approx T boxAtom i p else 0) = ⟪T - approx T boxAtom i,boxAtom b⟫ := by
    rw [PiLp.inner_apply]
    simp [boxAtom]
  rw [ht]
  apply (mul_le_mul_of_nonneg_right (residual T boxAtom i b) (Real.sqrt_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul (he.trans (Submodule.norm_starProjection_apply_le _ _)) hb
    (norm_nonneg _) (norm_nonneg _)

end GraphRegularity
