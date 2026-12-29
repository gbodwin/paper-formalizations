import Spanning.Process

/-! Uniform, adaptive batches. A bad tape is charged only at the first exit
where the bound fails. Subsequent histories are unrestricted. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {M L R j fuel : ℕ} {z : RunState V}

def risky (G : Graph V) (M R j : ℕ) (z : RunState V) :=
  if M < (successes G z.cur z.b).card then
    misses (pool G z.cur z.b) (successes G z.cur z.b) (lengthAt R j z.b)
  else ∅

theorem risky_subset (G : Graph V) (M R j : ℕ) (z : RunState V) :
    risky G M R j z ⊆ tapes (pool G z.cur z.b) (lengthAt R j z.b) := by
  unfold risky
  split
  · exact filter_subset _ _
  · exact empty_subset _

structure Parameters (V : Type) [Fintype V] (L M R : ℕ) : Prop where
  large : Fintype.card V ≤ 2^L
  small : L*M ≤ Fintype.card V
  rpos : 0 < R
  scale : Fintype.card V ≤ R*(M+1)

theorem risky_bound (p : Parameters V L M R) (v : Valid G M L fuel z) (j : ℕ) :
    2^j * (risky G M R j z).card ≤ (tapes (pool G z.cur z.b) (lengthAt R j z.b)).card := by
  unfold risky
  split
  · rename_i bad
    exact bad_streak v.past (le_trans (Nat.mul_le_mul_right M v.index) p.small)
      p.rpos p.scale bad j
  · simp

theorem Valid.safe (v : Valid G M L (fuel+1) z) (lt : z.b < L)
    {w : Fin (lengthAt R j z.b) → V × V}
    (hw : w ∈ tapes (pool G z.cur z.b) (lengthAt R j z.b))
    (safe : w ∉ risky G M R j z) :
    Valid G M L fuel (take z (first (successes G z.cur z.b) w)) := by
  cases h : first (successes G z.cur z.b) w with
  | some e => exact v.change (first_some h)
  | none =>
    apply v.advance lt
    by_contra! bad
    apply safe
    rw [risky,ite_eq_left bad]
    exact mem_filter.mpr ⟨hw,first_none h⟩

/-- General event bound. Each good node costs at most one more unit of
failure budget than its good children, even with state-dependent tape lengths. -/
theorem adaptive (p : Parameters V L M R) (j : ℕ) (P : RunState V → Prop)
    [DecidablePred P] (finish : ∀ u : ℕ × RunState V, Valid G M L u.1 u.2 → u.2.b = L → ¬ P u.2)
    (v : Valid G M L fuel z) :
    Dice.prob P (process G L R j fuel z) * ((2^j : ℕ) : ℚ) ≤ fuel := by
  induction fuel generalizing z with
  | zero =>
    have room := v.room
    have ix := v.index
    have endp := finish (0,z) v (by change z.b = L; omega)
    simp [process,Dice.prob,endp]
  | succ k ih =>
    rw [process]
    split
    · rename_i lt
      dsimp only
      split
      · rename_i live
        rw [Nat.cast_succ]
        apply Dice.step P live _ (2^j) k (risky_bound p v j) (risky_subset G M R j z)
        intro w hw hs
        exact ih (v.safe lt hw hs)
      · rename_i empty
        have sub := success_subset G z.cur z.b
        rw [no_tapes empty] at sub
        have ok : (successes G z.cur z.b).card ≤ M := by
          simpa using le_trans (card_le_card sub) (show (∅ : Graph V).card ≤ M by simp)
        exact le_trans (ih (v.advance lt ok)) (by exact_mod_cast Nat.le_succ k)
    · rename_i done
      have ix := v.index
      have endp := finish (k+1,z) v (by change z.b = L; omega)
      simp only [Dice.prob,ite_eq_right endp,zero_mul]
      exact Nat.cast_nonneg _

def meets (G : Graph V) (L M : ℕ) (z : RunState V) : Prop :=
  z.b = L ∧ Past G z.cur L M z.exit ∧ Spans G (output G z.cur) ∧
  (output G z.cur).card ≤ Fintype.card V - 1 + L*M

open Classical in
/-- Lemmas 2.3 and 2.5 for the ideal incident-edge sampler. The failure
probability for any violation is at most (n+L)/2^j. -/
theorem joint (G : Graph V) (p : Parameters V L M R) (j : ℕ) :
    Dice.prob (fun z => ¬meets G L M z)
      (process G L R j (Fintype.card V + L) initial) * ((2^j : ℕ) : ℚ) ≤
        ((Fintype.card V + L : ℕ) : ℚ) := by
  apply adaptive p j _ _ (valid_initial G L M)
  intro u v eq no
  have past : Past G u.2.cur L M u.2.exit := by
    have h := v.past
    rw [eq] at h
    exact h
  exact no ⟨eq,past,lemma_2_4 v.built,size_at_exits v.built p.large u.2.exit
    (fun i hi => (past i hi).1) (fun i hi => (past i hi).2)⟩

end Spanning.State
