import Spanning.Timed

namespace Spanning.Sampling.Lottery
open Finset
variable {A B : Type} (a : Lottery A)

theorem mix_range {l x y p : ℚ} (lo : 1/2 ≤ p) (hi : p ≤ 1)
    (hx : l ≤ x ∧ x ≤ 1) (hy : l ≤ y ∧ y ≤ 1) :
    l ≤ mix x y p ∧ mix x y p ≤ 1 := by
  have pp := (show (0:ℚ) ≤ 1/2 by norm_num).trans lo
  have nn := sub_nonneg.mpr hi
  unfold mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 pp,mul_le_mul_of_nonneg_left hy.1 nn]
  · linarith [mul_le_mul_of_nonneg_left hx.2 pp,mul_le_mul_of_nonneg_left hy.2 nn]

theorem sum_range {S : Finset B} {w f : B → ℚ} {l : ℚ}
    (nn : ∀ i ∈ S, 0 ≤ w i) (unit : ∑ i ∈ S, w i = 1)
    (b : ∀ i ∈ S, l ≤ f i ∧ f i ≤ 1) :
    l ≤ ∑ i ∈ S, w i * f i ∧ ∑ i ∈ S, w i * f i ≤ 1 := by
  constructor
  · have h := sum_le_sum (s := S) fun i hi =>
      mul_le_mul_of_nonneg_left (b i hi).1 (nn i hi)
    rwa [← sum_mul,unit,one_mul] at h
  · exact (sum_le_sum (s := S) fun i hi =>
      mul_le_of_le_one_right (nn i hi) (b i hi).2).trans unit.le

theorem run_range {next : A → ℕ → ℚ} {l : ℚ}
    (low : l ≤ 1) (h : ∀ e ∈ a.edges, ∀ t, l ≤ next e t ∧ next e t ≤ 1) (t : ℕ) :
    l ≤ a.run next t ∧ a.run next t ≤ 1 := by
  apply sum_range a.wpos a.wsum
  induction t with
  | zero => exact fun _ _ => ⟨low,le_rfl⟩
  | succ t ih =>
    intro i hi
    rw [runAt]
    apply mix_range (a.inner i hi).1 (a.inner i hi).2 _ (ih i hi)
    apply sum_range (a.nonneg i hi) (a.distrib i hi)
    intro e he
    exact mix_range (a.correction e he).1 (a.correction e he).2
      (h e he _) (sum_range a.wpos a.wsum ih)

theorem batch_range {m : ℕ} {next : (Fin m → A) → ℕ → ℚ} {l : ℚ}
    (low : l ≤ 1) (h : ∀ w ∈ tapes a.edges m, ∀ t, l ≤ next w t ∧ next w t ≤ 1)
    (t : ℕ) : l ≤ a.batch m next t ∧ a.batch m next t ≤ 1 := by
  induction m generalizing t with
  | zero => exact h Fin.elim0 (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i) _
  | succ m ih =>
    rw [batch]
    apply run_range _ low
    intro e he t'
    exact ih (fun w hw => h _ (in_tape.mpr ⟨he,hw⟩)) t'

end Spanning.Sampling.Lottery

namespace Spanning.Sampling.Machine
open State
variable {n L R j : ℕ} {I : Input n}

theorem timed_range (o : Order n) (large : n ≤ 2^L) (P : Outcome n → Prop)
    [DecidablePred P] {l : ℚ} (low : l ≤ 1)
    (le : ∀ x, l ≤ if P x then 1 else 0)
    (fuel : ℕ) {z : RunState (Vertex n)} {m : Machine n}
    (v : Valid m I z.cur z.b) (d u t : ℕ) :
    l ≤ timed I o L R j large P fuel z m v d u t ∧
      timed I o L R j large P fuel z m v d u t ≤ 1 := by
  have leaf : ∀ x, l ≤ (if P x then (1:ℚ) else 0) ∧ (if P x then (1:ℚ) else 0) ≤ 1 :=
    fun x => ⟨le x,by split <;> norm_num⟩
  induction fuel generalizing z m d u t with
  | zero => exact leaf _
  | succ k ih =>
    simp only [timed]
    split
    · split
      · apply Lottery.batch_range _ low
        exact fun _ _ _ => ih _ _ _ _
      · exact ih _ _ _ _
    · exact leaf _

end Spanning.Sampling.Machine
