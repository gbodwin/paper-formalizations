import SelectorRunBuffer
open GraphRegularity GraphRegularity.PositiveSelector NotesBridge
namespace SelectorRun
variable {m n : ℕ}

structure NormAnswer where
  squared : ℚ
  work : ℕ
  queries : ℕ

/-- A single call on a nonnegative padded input. Compute the absolute
rational key directly without trimming or evaluating a square root. -/
def normRun (L : DenseOptimizer (m+n)) (A : Data m n) : NormAnswer :=
  if m = 0 ∨ n = 0 then ⟨0,4,0⟩ else
    let w := buffered L (pad A) (unit _)
    let C := w.masks.getD (fun _ => true,fun _ => true)
    let x := score (pad A) (unit _) C
    ⟨|x.1.2|,w.work+x.2+16,w.queries⟩

def normCost (m n : ℕ) := bufferedCost (m+n) (m+n)+scoreCost (m+n)+16

theorem norm_count (L : DenseOptimizer (m+n)) (A : Data m n) :
    (normRun L A).work ≤ normCost m n ∧
    (normRun L A).queries = if m = 0 ∨ n = 0 then 0 else (m+n)^4 := by
  obtain ⟨_,c,q⟩ := buffered_ok L (pad A) (unit _)
  have e : W (unit (m+n)) = m+n := by simp [W,unit]
  rw [e] at c q
  rw [show (m+n)^4 = (m+n)^2*(m+n)^2 by ring]
  unfold normRun normCost
  split
  · exact ⟨by dsimp only; omega,rfl⟩
  · simp only [score_eq]
    exact ⟨Nat.add_le_add_right (Nat.add_le_add_right c _) _,q⟩

theorem best_value {A : Data m n} {C : Pair (m+n)}
    (h : ∀ D : Pair (m+n), 0 < volN (unit _) D.1 →
      0 < volN (unit _) D.2 → objective A D ≤ objective A C) :
    objective A C = Notes.topCut 1 (real A) := by
  have mx := CutReview.greatest (real A)
  refine le_antisymm ((trim_score A C).trans (mx.2 ⟨trim C,rfl⟩)) ?_
  obtain ⟨B,e⟩ := mx.1
  rw [← e]
  change CutReview.score (real A) B.1 B.2 ≤ objective A C
  by_cases he : B.1 = ∅ ∨ B.2 = ∅
  · rw [empty_score A B he]
    exact abs_nonneg _
  have l := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (not_or.mp he).1)
  have r := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (not_or.mp he).2)
  rw [← extend_score A B]
  exact h _ (by rw [(volumes B).1]; exact l) (by rw [(volumes B).2]; exact r)

theorem norm_exact {L : DenseOptimizer (m+n)} {A : Data m n}
    (ha : ∀ i j, 0 ≤ A i j) (hl : 0 < m → 0 < n → LP.Exact (asLP L)) :
    ((normRun L A).squared:ℝ) = Notes.topCut 1 (real A)^2 := by
  unfold normRun
  split
  next h =>
    have e := (empty_input (LP.adapter (asLP L)) A h).2
    simp [e]
  next h =>
    have hw : 0 < W (unit (m+n)) := by simpa [W,unit] using (show 0 < m+n by omega)
    have hx := hl (by omega) (by omega)
    obtain ⟨C,sel,uc,vc,best⟩ :=
      absolute (pad_nonneg ha) (LP.solves hx _ _) hw
    have win := (buffered_ok L (pad A) (unit _)).1.trans sel
    have opt := best_value (C := C) (A := A) best
    have hp := (valid _ _).mpr ⟨uc,vc⟩
    simp only [win,Option.getD_some,score_eq,Rat.cast_abs,Search.key_eq _ _ C hp,
      PositiveSelector.score_eq,abs_mul,abs_abs]
    rw [← opt,sq]
    rfl

theorem notes {L : DenseOptimizer (m+n)} {A : Data m n}
    (ha : ∀ i j, 0 ≤ A i j) (hl : 0 < m → 0 < n → LP.Exact (asLP L)) :
    let z := normRun L A
    z.work ≤ normCost m n ∧ z.queries ≤ (m+n)^4 ∧
    (z.squared:ℝ) = Notes.topCut 1 (real A)^2 ∧
    Real.sqrt (z.squared:ℝ) = Notes.topCut 1 (real A) := by
  obtain ⟨c,q⟩ := norm_count L A
  have nn : 0 ≤ Notes.topCut 1 (real A) :=
    (score_nn A (∅,∅)).trans ((CutReview.greatest (real A)).2 ⟨(∅,∅),rfl⟩)
  have e := norm_exact ha hl
  exact ⟨c,by rw [q]; split <;> simp,e,by rw [e,Real.sqrt_sq nn]⟩

end SelectorRun
